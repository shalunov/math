module
public import IU156LeviEnd

/-! Robinson 12.3.6(ii)–(iv), as cited by Invariants and Universality,
p. 302. All conclusions use Mathlib's left commutators. -/
@[expose] public section
open scoped commutatorElement IsMulCommutative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Levi
noncomputable section

private theorem expand {R : Type u} [Ring R] (Y Z : R) (hy : Y * Y = 0) (hz : Z * Z = 0) :
    (Y + Z + Y * Z) * (-Z + -Y + (-Z) * (-Y)) = -(Y * Z) + -(Z * Y) := by
  have hzz : Z * (Z * Y) = 0 := by rw [← mul_assoc, hz, zero_mul]
  simp only [add_mul, mul_add, mul_neg, neg_mul, neg_neg, mul_assoc, hy, hz, hzz, mul_zero]
  abel

variable {G : Type u} [Group G] (h : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1)
include h

section Operators
variable (A : Subgroup G) [A.Normal] [IsMulCommutative A]

/-- Robinson (5), by expanding the product for yz and its inverse. -/
theorem D_anti (y z : G) : D A y * D A z = -(D A z * D A y) := by
  have he : D A (y * z) * D A ((y * z)⁻¹) = 0 := by
    rw [D_inv h, mul_neg (D A (y * z)) (D A (y * z)), D_sq h, neg_zero]
  rw [D_mul A y z, mul_inv_rev, D_mul, D_inv h, D_inv h,
    expand _ _ (D_sq h A y) (D_sq h A z)] at he
  rw [← neg_add, neg_eq_zero] at he
  exact eq_neg_iff_add_eq_zero.mpr he

/-- Expand the anticommutator with a product as in part (iv). -/
theorem D_triple (y z t : G) :
    D A y * (D A z * D A t) + D A y * (D A z * D A t) = 0 := by
  have he := eq_neg_iff_add_eq_zero.mp (D_anti h A y (z * t))
  have ht : D A z * D A t * D A y = D A y * (D A z * D A t) := by
    rw [mul_assoc, D_anti h A t y, mul_neg (D A z) (D A y * D A t), ← mul_assoc, D_anti h A z y, neg_mul (D A y * D A z) (D A t),
      neg_neg, mul_assoc]
  rw [D_mul, mul_add, mul_add, add_mul, add_mul, ht, D_anti h A z y, D_anti h A t y] at he
  exact Eq.trans (by abel) he

theorem val_double (y z : G) (a : Additive A) :
    val A (D A z (D A y a)) = ⁅⁅val A a, y⁆, z⁆ := by
  rw [val_D, val_D, ← commutatorElement_inv (val A a) y, inv_right h]

end Operators

theorem flip (x y z : G) : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆⁻¹ := by
  let A := Subgroup.normalClosure ({x} : Set G)
  let : IsMulCommutative A := normal_abelian h x
  let a : Additive A := Additive.ofMul ⟨x, Subgroup.subset_normalClosure (Set.mem_singleton x)⟩
  have he : D A z (D A y a) = -(D A y (D A z a)) := DFunLike.congr_fun (D_anti h A z y) a
  have e := congrArg (val A) he
  rw [val_double h, val_neg, val_double h] at e
  exact e

/-- Robinson 12.3.6(ii). -/
theorem cycle (x y z : G) : ⁅⁅x, y⁆, z⁆ = ⁅⁅z, x⁆, y⁆ := by
  rw [flip h, ← commutatorElement_inv x z, inv_left h, commutatorElement_inv]

theorem hall_factor (x y z : G) :
    x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹ = ⁅⁅x, y⁆, z⁆⁻¹ := by
  rw [inv_left h, ← commutatorElement_inv x y, inv_left h, ← commutatorElement_inv ⁅x,y⁆ z]
  have e : Commute x ⁅⁅x,y⁆,z⁆ := by
    rw [cycle h x y z, cycle h z x y]
    exact (comm_right h _ x).symm
  rw [e.inv_right.eq, mul_inv_cancel_right]

/-- Robinson 12.3.6(iii). The three Hall–Witt factors coincide. -/
theorem cube (x y z : G) : ⁅⁅x, y⁆, z⁆ ^ (3 : ℕ) = 1 := by
  have e := conj_commutatorElement_left_commutatorElement_mul x y z
  rw [hall_factor h, mul_assoc _ z, mul_assoc _ (_ * ⁅⁅z⁻¹, x⁆, y⁆), hall_factor h,
    mul_assoc _ y, mul_assoc _ (_ * ⁅⁅y⁻¹, z⁆, x⁆), hall_factor h,
    ← cycle h x y z, cycle h y z x] at e
  rw [← inv_eq_one, ← inv_pow, pow_succ, pow_two]
  exact e

theorem four_square (x y z t : G) : ⁅⁅⁅x, y⁆, z⁆, t⁆ ^ (2 : ℕ) = 1 := by
  let A := Subgroup.normalClosure ({x} : Set G)
  let : IsMulCommutative A := normal_abelian h x
  let a : Additive A := Additive.ofMul ⟨x, Subgroup.subset_normalClosure (Set.mem_singleton x)⟩
  let b := D A t (D A z (D A y a))
  have he : b + b = 0 := DFunLike.congr_fun (D_triple h A t z y) a
  have hv : val A b = ⁅⁅⁅x,y⁆,z⁆,t⁆⁻¹ := by
    unfold b
    rw [val_D, val_double h, commutatorElement_inv]
    rfl
  have e : val A b * val A b = 1 := congrArg (val A) he
  rw [hv, ← pow_two, inv_pow, inv_eq_one] at e
  exact e

/-- Robinson 12.3.6(iv). The square and cube are both trivial. -/
theorem four (x y z t : G) : ⁅⁅⁅x, y⁆, z⁆, t⁆ = 1 := by
  have e := cube h ⁅x, y⁆ z t
  rw [pow_succ, four_square h, one_mul] at e
  exact e

#print axioms cycle
#print axioms cube
#print axioms four

end
end IU.Root.Ch17.JointGroups.Boundary.Levi
