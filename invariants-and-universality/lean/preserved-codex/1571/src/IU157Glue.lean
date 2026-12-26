module
public import IU157Obstruction
public import Mathlib.Algebra.Group.Defs

/-! A rectangle modulo the centre or annihilator. A map on triples can cancel
repetitions in positions (1,3) or (2,3), but separates single-coordinate changes. -/
@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

structure Patch {M B : Type u} (R : M → M → M → M → Prop) (q : M → M → M → B) : Prop where
  diag : ∀ x y, R x y x y
  parallel : ∀ x y, R x x y y
  cancel : ∀ {x y z w t a}, R x y z w → R t y z w → (q x a x = q t a t ∧ q a x x = q a t t)
  separate : ∀ {x t a b}, (q x a a = q t b b → x = t) ∧ (q a x a = q b t b → x = t)

structure AddPatch {M B : Type u} [AddCommGroup M] [AddCommGroup B] {K : Type v}
    (f : M → M → M) (s : K → M → M) (g : B → B → B) (r : K → B → B) where
  R : M → M → M → M → Prop
  q : M → M → M → B
  patch : Patch R q
  neg : ∀ x y z w, R x y z w → R (-x) (-y) (-z) (-w)
  add : ∀ x y z w x' y' z' w', R x y z w → R x' y' z' w' →
    R (x + x') (y + y') (z + z') (w + w')
  mul : ∀ x y z w x' y' z' w', R x y z w → R x' y' z' w' →
    R (f x x') (f y y') (f z z') (f w w')
  smul : ∀ k x y z w, R x y z w → R (s k x) (s k y) (s k z) (s k w)
  map_zero : q 0 0 0 = 0
  map_neg : ∀ x y z, q (-x) (-y) (-z) = -q x y z
  map_add : ∀ x y z x' y' z', q (x + x') (y + y') (z + z') = q x y z + q x' y' z'
  map_mul : ∀ x y z x' y' z', q (f x x') (f y y') (f z z') = g (q x y z) (q x' y' z')
  map_smul : ∀ k x y z, q (s k x) (s k y) (s k z) = r k (q x y z)

end IU.Root.Ch17.JointGroups.Boundary.Olive
