import IU13BWIdentify

/-! Actual membership between two interpretations is the membership
test in the quotient by the same labelled filter. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

include C in
theorem quotient_member (tf : Same A g W T) (tx : M.isTrans X)
    (mx : M.mem x X) (my : M.mem y X)
    (vx : Value (extension A g) T (check A g x) Y)
    (vy : Value (extension A g) T (check A g y) Z) :
    w.mem (w.name x) (w.name y) ↔ (extension A g).mem Y Z := by
  let i := base A g
  have et := trans_image i tx
  rw [w.members]
  constructor
  · rintro ⟨z,p,hp,d,r⟩
    have child := (visible A g tf y z).mpr ⟨p,hp,d⟩
    have mz := (i.mem _ _).mp (child.inside et ((i.mem _ _).mpr my))
    obtain ⟨a,v,m⟩ := vy.children.1 _ child
    exact (quotient_value A g C w tf tx mz mx v vx).mp r ▸ m
  · intro h
    obtain ⟨a,u,v⟩ := vy.children.2 _ h
    obtain ⟨z,mz,rfl⟩ := (i.members _ _).mp (u.inside et ((i.mem _ _).mpr my))
    obtain ⟨p,hp,l⟩ := (visible A g tf y z).mp u
    exact ⟨z,p,hp,l,(quotient_value A g C w tf tx mz mx v vx).mpr rfl⟩

include w in
theorem interpreted (tf : Same A g W T) (tx : M.isTrans X)
    (mx : M.mem x X) (my : M.mem y X)
    (vx : (extension A g).Val T (check A g x) Y)
    (vy : (extension A g).Val T (check A g y) Z) :
    (Y = Z ↔ ∃ p ∈ W, Bisim M C.edges p x y) ∧
    ((extension A g).mem Y Z ↔ ∃ p ∈ W, Belongs M C.edges p x y) := by
  let i := base A g
  have et := trans_image i tx
  have a := (val_iff et ((i.mem _ _).mpr mx)).mp vx
  have b' := (val_iff et ((i.mem _ _).mpr my)).mp vy
  refine ⟨(quotient_value A g C w tf tx mx my a b').symm.trans (seen_bisim C w _ _),?_⟩
  apply (quotient_member A g C w tf tx mx my a b').symm.trans
  exact satisfaction C w (.mem 0 1) (push x (M.env y))

end IU13B1.SmallNames
