import IU11121RowsClosedMeet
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

theorem survivor_sequence (std : StandardApp V) (law : Data V J Z b c d μ)
    (mf : V.Map F V.omega c) (dec : Descending V F) (I h f g : V.obj) :
    ∃ G, V.Map G V.omega c ∧ Descending V G ∧ ∀ n, V.mem n V.omega →
      Survivors V J Z μ I h f g (V.app F n) (V.app G n) := by
  obtain ⟨R,rr⟩ := V.relate V.omega c
    (push F (push J (push Z (push μ (push I (push h (push f (V.env g))))))))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧
      Survivors V (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) a (z 1))
    (by unfold Survivors;repeat' first | apply noAlarmD std | apply D.some | apply D.both | apply D.atPair | apply D.every | apply D.iff | apply D.atom)
  change V.Rel V.omega c R (fun i U => ∃ a, V.atPair F i a ∧ Survivors V J Z μ I h f g a U) at rr
  obtain ⟨G,mg,ev⟩ := select rr (by
    intro i mi
    obtain ⟨U,su⟩ := survivors std J Z μ I h f g (V.app F i)
    exact ⟨U,su.field std law (mf.2 _ mi).1,_,(mf.2 _ mi).2,su⟩)
  have read (i) (mi : V.mem i V.omega) : Survivors V J Z μ I h f g (V.app F i) (V.app G i) := by
    obtain ⟨a,e,s⟩ := ev i mi
    rw [map_at mf e];exact s
  exact ⟨G,mg,fun i mi => (read _ (V.laws.infinity.1.2 _ mi)).mono (read _ mi) std law
    (mf.2 _ (V.laws.infinity.1.2 _ mi)).1 (mf.2 _ mi).1 (dec _ mi),read⟩

theorem section_core (std : StandardApp V) (law : Data V J Z b c d μ)
    (cl : ProductClosed V Z c S) (pos : IU11121.Positive V.toSets b μ S)
    (ord : V.Ordinal L) (sub : V.sub I L) (cnt : V.AtMost I V.omega) (pf : PrefixSet V I h) :
    ∃ A, V.sub A S ∧ ProductClosed V Z c A ∧ IU11121.Positive V.toSets b μ A ∧
      ∀ i, V.mem i I → SectionsBounded V J Z c μ (V.app h i) A := by
  obtain ⟨x,mx⟩ := inhabited_of_ne pos.2
  obtain ⟨px,y,my,xy⟩ := (law.cut pos.1).2.1 _ mx
  obtain ⟨py,t,mt,yt⟩ := (law.cut pos.1).2.1 _ my
  obtain ⟨f,g,th⟩ := thresholds ord sub cnt px py xy
  obtain ⟨F,mf,dec,inf⟩ := cl.approx law
  obtain ⟨G,mg,dg,read⟩ := survivor_sequence std law mf dec I h f g
  obtain ⟨A,ma,ca,meet,bd,compactG⟩ := closed_meet law mg dg
  have asub : V.sub A S := fun _ m => (inf _).mpr fun _ k =>
    ((read _ k _).mp (((meet _).mp m) _ k)).1
  obtain ⟨z,cz,nz,lo⟩ := survivor_root std law pf th py ((law.cut pos.1).2.1 _ mt).1 yt
  have mass := bd z cz (by
    intro n mn
    have set := (mf.2 _ mn).1
    exact lo _ _ set (read _ mn) (law.mono pos.1 (law.field set)
      (fun _ m => ((inf _).mp m) n mn) _ mt))
  refine ⟨A,asub,ca,⟨ma,fun e => nz (empty_bound (by rwa [e] at mass))⟩,?_⟩
  intro i mi
  obtain ⟨r,cr,nr,keep⟩ := survivor_bound std law pf th mi
  refine ⟨r,cr,nr,?_⟩
  intro w U B mw mu au fr
  obtain ⟨n,mn,su⟩ := compactG U mu au
  obtain ⟨D,fd⟩ := frozen std J Z (V.app h i) w (V.app G n)
  have wz := law.sub ma _ mw
  have lower := keep _ _ w _ (mf.2 _ mn).1 (read _ mn) ((meet _).mp mw _ mn) fd
  exact join_sub (V:=V) lower (law.mono (law.field (fd.field law wz (mg.2 _ mn).1))
    (law.field (fr.field law wz mu)) (fd.mono fr su))

end
end IU11121.Spectra.FreshRows
