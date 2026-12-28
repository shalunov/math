import IU11121RowsDigitWords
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem bit_toggle (sp : Space V a Y) (mk : V.mem k a) :
    ∃ d, FlipPair V Y d ∧ ∀ y, V.mem y Y →
      (∀ i, V.mem i a → i ≠ k → V.app (V.app d y) i = V.app y i) ∧
      ((V.app y k = V.empty ∧ V.app (V.app d y) k = V.one) ∨
       (V.app y k = V.one ∧ V.app (V.app d y) k = V.empty)) := by
  obtain ⟨d,md,ev⟩ := flip_all (V.singleton k) sp
  have m (y) (my : V.mem y Y) (i) (mi : V.mem i a) :=
    (((sp _).mp my).2 i mi).1
  refine ⟨d,⟨md,?_⟩,?_⟩
  · intro y my
    have dy := (md.2 _ my).1
    have ddy := (md.2 _ dy).1
    apply V.map_ext ((sp _).mp ddy) ((sp _).mp my)
    intro i mi
    have h := two_state (m _ my _ mi) (m _ dy _ mi) (m _ dy _ mi) (m _ ddy _ mi)
      ((ev _ my _ mi).trans (ev _ dy _ mi).symm)
    exact (h.mpr rfl).symm
  intro y my
  refine ⟨fun _ mi ne => ((ev _ my _ mi).mpr fun h => ne ((singleton_iff V.laws _ _).mp h)).symm,?_⟩
  have ne : V.app y k ≠ V.app (V.app d y) k := fun e =>
    (ev _ my _ mk).mp e ((singleton_iff V.laws _ _).mpr rfl)
  rcases (two_iff V.laws _).mp (m _ my _ mk) with u|u <;>
    rcases (two_iff V.laws _).mp (m _ (md.2 _ my).1 _ mk) with v|v
  · exact (ne (u.trans v.symm)).elim
  · exact .inl ⟨u,v⟩
  · exact .inr ⟨u,v⟩
  exact (ne (u.trans v.symm)).elim

theorem lift_toggle (pr : V.Product X Y J) (flip : FlipPair V Y d) :
    ∃ f, FlipPair V J f ∧ ∀ x y, V.mem x X → V.mem y Y →
      V.app f (V.ordered x y) = V.ordered x (V.app d y) := by
  obtain ⟨R,rr⟩ := V.relate J J (V.env d)
    (fun z => ∃ x y a, z 0 = V.ordered x y ∧ V.atPair (z 2) y a ∧ z 1 = V.ordered x a)
    (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro j mj
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
    exact ⟨_,(pr _).mpr ⟨x,_,mx,(flip.1.2 _ my).1,rfl⟩,x,y,_,rfl,(flip.1.2 _ my).2,rfl⟩)
  have eq (x y) (mx : V.mem x X) (my : V.mem y Y) :
      V.app f (V.ordered x y) = V.ordered x (V.app d y) := by
    obtain ⟨u,v,a,e,h,l⟩ := ev _ ((pr _).mpr ⟨x,y,mx,my,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered x y = V.ordered u v from e)
    rw [map_at flip.1 (show V.atPair d y a from h)]
    exact l
  refine ⟨f,⟨mf,?_⟩,eq⟩
  intro j mj
  obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
  rw [eq _ _ mx my,eq _ _ mx (flip.1.2 _ my).1,flip.2 _ my]

theorem input_projection (pr : V.Product X Y J) :
    ∃ π, V.Map π J X ∧ ∀ x y, V.mem x X → V.mem y Y → V.app π (V.ordered x y) = x := by
  obtain ⟨R,rr⟩ := V.relate J X (V.env J)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by sets16410)
  obtain ⟨π,mp,ev⟩ := select rr (by
    intro j mj
    obtain ⟨x,y,mx,_,rfl⟩ := (pr _).mp mj
    exact ⟨_,mx,y,rfl⟩)
  refine ⟨π,mp,?_⟩
  intro x y mx my
  obtain ⟨z,e⟩ := ev _ ((pr _).mpr ⟨x,y,mx,my,rfl⟩)
  exact (ordered_inj (M:=V) (show V.ordered x y = V.ordered (V.app π (V.ordered x y)) z from e)).1.symm

end
end IU11121.Spectra.FreshRows
