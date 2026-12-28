import IU11121RowsSectionCore
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

theorem SectionsBounded.positive (bound : SectionsBounded V J Z c μ H S)
    (std : StandardApp V) (law : Data V J Z b c g μ) (cl : ProductClosed V Z c S)
    (mw : V.mem w S) :
    ∃ B, IU11121.Positive V.toSets b μ B ∧ ProductClosed V Z c B ∧ Frozen V J Z H w S B := by
  obtain ⟨F,mf,dec,inf⟩ := cl.approx law
  have wz : V.mem w Z := law.sub (law.field (mf.2 _ V.laws.infinity.1.1).1) _
    ((inf _).mp mw _ V.laws.infinity.1.1)
  obtain ⟨R,rr⟩ := V.relate V.omega c
    (push F (push J (push Z (push H (V.env w)))))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Frozen V (z 3) (z 4) (z 5) (z 6) a (z 1))
    (by unfold Frozen Clamp; solveTree11121 std)
  change V.Rel V.omega c R (fun i U => ∃ a, V.atPair F i a ∧ Frozen V J Z H w a U) at rr
  obtain ⟨G,mg,ev⟩ := select rr (by
    intro i mi
    obtain ⟨U,fr⟩ := frozen std J Z H w (V.app F i)
    exact ⟨U,fr.field law wz (mf.2 _ mi).1,_,(mf.2 _ mi).2,fr⟩)
  have read (i) (mi : V.mem i V.omega) : Frozen V J Z H w (V.app F i) (V.app G i) := by
    obtain ⟨a,e,s⟩ := ev _ mi
    rw [map_at mf e];exact s
  obtain ⟨B,mb,cb,meet,bd,_⟩ := closed_meet law mg
    (fun i mi => (read _ (V.laws.infinity.1.2 _ mi)).mono (read _ mi) (dec _ mi))
  obtain ⟨z,cz,nz,lo⟩ := bound
  have mass := bd z cz (fun i mi => lo w _ _ mw (mf.2 _ mi).1
    (fun _ m => (inf _).mp m i mi) (read _ mi))
  refine ⟨B,⟨mb,fun e => nz (empty_bound (by rwa [e] at mass))⟩,cb,?_⟩
  intro t
  rw [meet]
  constructor
  · intro hit
    have tz := ((read _ V.laws.infinity.1.1 _).mp (hit _ V.laws.infinity.1.1)).1
    obtain ⟨u,mu,cu⟩ := clamp law.alg.1 wz tz H
    exact ⟨tz,u,(inf _).mpr fun i mi =>
      ((read i mi).read law.alg.1 (law.sub (law.field (mf.2 _ mi).1)) tz mu cu).mp (hit _ mi),cu⟩
  rintro ⟨tz,u,mu,cu⟩ i mi
  exact (read _ mi _).mpr ⟨tz,u,(inf _).mp mu i mi,cu⟩

theorem section_thinning (std : StandardApp V) (law : Data V J Z b c d μ)
    (pos : IU11121.Positive V.toSets b μ S)
    (ord : V.Ordinal L) (sub : V.sub I L) (cnt : V.AtMost I V.omega) (pf : PrefixSet V I h) :
    ∃ A, V.sub A S ∧ ProductClosed V Z c A ∧ IU11121.Positive V.toSets b μ A ∧
      ∀ i, V.mem i I → SectionsBounded V J Z c μ (V.app h i) A ∧
        ∀ w, V.mem w A → ∃ B, IU11121.Positive V.toSets b μ B ∧ ProductClosed V Z c B ∧
          Frozen V J Z (V.app h i) w A B := by
  obtain ⟨C,cc,cs,pc⟩ := compact_part law pos
  obtain ⟨A,ac,ca,pa,bd⟩ := section_core std law cc pc ord sub cnt pf
  exact ⟨A,join_sub (V:=V) ac cs,ca,pa,fun i mi => ⟨bd i mi,fun _ m => (bd i mi).positive std law ca m⟩⟩

end
end IU11121.Spectra.FreshRows
