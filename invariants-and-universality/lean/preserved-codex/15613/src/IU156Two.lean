module
public import IU156TwoAction
public import Mathlib.Algebra.Field.ZMod

/-! Corollary 15.6.3, p. 302. The split group of order 64. The
augmentation filtration is (s,t), (st), 0 in the displayed coordinates. -/
@[expose] public section
open scoped commutatorElement
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small.Two

theorem cardK : Cardinal.lift.{u} (Cardinal.mk K) = 2 := by
  rw [Cardinal.mk_fintype, ZMod.card, Cardinal.lift_natCast]
  norm_num

def delta (v : V.{u}) (x : M.{u}) := act v x - x

theorem delta_coords (v : V.{u}) (m : M.{u}) : delta v m =
    (let (a,b) := v.down
     let (x,y,z,_) := m.down
     (⟨0, a*x, b*x, b*y + a*z + a*b*x⟩ : M.{u})) := by
  apply ULift.ext
  ext <;> simp [delta, act]
  abel

/-- Each single difference has square zero. -/
theorem delta_square (v : V.{u}) (m : M.{u}) : delta v (delta v m) = 0 := by
  apply ULift.ext
  ext <;> simp [delta_coords, mul_left_comm, mul_comm, CharTwo.add_self_eq_zero]

def tr (m : M.{u}) : Seed.{u} := SemidirectProduct.inl (ofAdd m)

/-- Every commutator is a translation in (s,t). -/
theorem comm (x y : Seed.{u}) :
    ⁅x, y⁆ = tr (delta x.right.toAdd y.left.toAdd - delta y.right.toAdd x.left.toAdd) := by
  rw [commutatorElement_def, mul_assoc (x * y), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · apply toAdd.injective
    simp only [tr, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd]
    change x.left.toAdd + act x.right.toAdd y.left.toAdd =
      _ + (y.left.toAdd + act y.right.toAdd x.left.toAdd)
    unfold delta
    abel
  · simp only [tr, SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, mul_comm]

theorem comm_tr (m : M.{u}) (x : Seed.{u}) :
    ⁅tr m, x⁆ = tr (-(delta x.right.toAdd m)) := by
  rw [comm]
  simp [tr, delta, act_zero]

/-- One more difference lands in (st), then the next vanishes. -/
theorem delta_two (u v : V.{u}) (m : M.{u}) (hm : m.down.1 = 0) :
    delta u (-(delta v m)) = 0 := by
  apply ULift.ext
  ext <;> simp [delta_coords, hm]

theorem four (x y z t : Seed.{u}) : ⁅⁅⁅x, y⁆, z⁆, t⁆ = 1 := by
  rw [comm x y, comm_tr, comm_tr, delta_two, neg_zero]
  · simp [tr]
  · simp [delta_coords]

/-- The linear part of w is 1+s, with translation 1. The element q
has linear part 1+t and zero translation. -/
def w : Seed.{u} := ⟨ofAdd ⟨1,0,0,0⟩, ofAdd ⟨1,0⟩⟩
def q : Seed.{u} := ⟨1, ofAdd ⟨0,1⟩⟩

theorem conjugate : q.{u} * w * q⁻¹ = (⟨ofAdd ⟨1,0,1,0⟩, ofAdd ⟨1,0⟩⟩ : Seed.{u}) := by
  decide

theorem fails : Fails Seed.{u} := by
  refine ⟨q, w, fun h => ?_⟩
  have e := ((Conjugation.two_engel_iff q w).mp h).eq
  rw [conjugate] at e
  have bad := congrArg (fun g : Seed.{u} => g.left.toAdd.down.2.2.2) e
  exact (by decide : (1 : K) ≠ 0) bad.symm

theorem three : Three Seed.{u} := by
  obtain ⟨a,b,h⟩ := fails.{u}
  exact ⟨four, a, b, b, h⟩

/-- The linear part squares to one. The square is a translation,
whose own square is one. -/
theorem pow_four (x : Seed.{u}) : x ^ 4 = 1 := by
  have right : (x ^ 2).right = 1 := by
    rw [pow_two, SemidirectProduct.mul_right]
    exact congrArg ofAdd (elemV x.right.toAdd)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (x ^ 2)]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, right, map_one, MulAut.one_apply]
    exact congrArg ofAdd (elemM (x ^ 2).left.toAdd)
  · simp only [SemidirectProduct.mul_right, right, one_mul, SemidirectProduct.one_right]

theorem exact4 : Exact 4 Seed.{u} := by
  refine ⟨pow_four, w, ?_⟩
  have hs : w.{u} ^ 2 ≠ 1 := by decide
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hs (pow_four w)

#print axioms cardK
#print axioms elemM
#print axioms elemV
#print axioms delta_square
#print axioms fails
#print axioms three
#print axioms exact4
end IU.Root.Ch17.JointGroups.Boundary.Small.Two
