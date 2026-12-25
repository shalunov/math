module
public import IU156Derivation
public import Mathlib.Algebra.CharP.Basic

/-!
Theorem 15.6.1, printed p. 302. Alternation, characteristic and class
in the exceptional Lie case. Products of adjoints are evaluated at a
variable argument, so the calculations use only Lie ring operations.
-/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.LieEngel

def Engel (G : Type u) [LieRing G] : Prop := ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 0

variable {G : Type u} [LieRing G] (h : Engel G)

theorem flip12 (x y z : G) : ⁅⁅x, y⁆, z⁆ = -⁅⁅y, x⁆, z⁆ := by
  rw [← lie_skew x y, neg_lie]

include h

/-- Polarize the repeated-entry law. -/
theorem flip23 (x y z : G) : ⁅⁅x, y⁆, z⁆ = -⁅⁅x, z⁆, y⁆ := by
  have e := h x (y + z)
  rw [lie_add x y z, add_lie, lie_add, lie_add, h, h, zero_add, add_zero] at e
  exact eq_neg_iff_add_eq_zero.mpr e

theorem cycle (x y z : G) : ⁅⁅x, y⁆, z⁆ = ⁅⁅y, z⁆, x⁆ := by
  rw [flip12 x y z, flip23 h y x z, neg_neg]

theorem third_repeat (x y : G) : ⁅⁅x, y⁆, x⁆ = 0 := by
  rw [flip12, h, neg_zero]

theorem adj_product (x y z : G) : ⁅x, ⁅y, z⁆⁆ = -⁅⁅x, y⁆, z⁆ := by
  rw [← lie_skew x _, cycle h x y z]

theorem three_times (x y z : G) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅x, y⁆, z⁆ + ⁅⁅x, y⁆, z⁆ = 0 := by
  have e := leibniz_lie x y z
  rw [adj_product h x y z, adj_product h y x z, flip12 y x z, neg_neg] at e
  exact eq_neg_iff_add_eq_zero.mp e.symm

omit h in
theorem coeff_zero {K : Type u} [Field K] [LieAlgebra K G] {v : G} (hv : v ≠ 0)
    {a : K} (he : a • v = 0) : a = 0 := by
  by_contra ha
  apply hv
  have e := congrArg (fun x : G => a⁻¹ • x) he
  simpa only [← mul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] using e

omit h in
theorem char_three (K : Type u) [Field K] {G : Type u} [LieRing G] [LieAlgebra K G]
    (h : Engel G) (a b c : G) (hne : ⁅⁅a, b⁆, c⁆ ≠ 0) : CharP K 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
  apply coeff_zero hne
  simpa only [Nat.cast_succ, Nat.cast_zero, zero_add, add_smul, one_smul]
    using (three_times h a b c)

theorem adj_square (x z : G) : ⁅x, ⁅x, z⁆⁆ = 0 := by
  rw [adj_product h, lie_self, zero_lie, neg_zero]

theorem adj_anticommute (x y z : G) : ⁅x, ⁅y, z⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
  have e := adj_square h (x + y) z
  rw [add_lie, add_lie, lie_add, lie_add, adj_square h, adj_square h, zero_add, add_zero] at e
  exact eq_neg_iff_add_eq_zero.mpr e

/-- Twice a product of adjoints is the adjoint of the bracket. -/
theorem twice_adj (x y z : G) : ⁅x, ⁅y, z⁆⁆ + ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ := by
  rw [lie_lie, adj_anticommute h y x z, sub_neg_eq_add]

theorem pair_commutes (x y z t : G) :
    ⁅x, ⁅y, ⁅z, t⁆⁆⁆ = ⁅z, ⁅x, ⁅y, t⁆⁆⁆ := by
  rw [adj_anticommute h y z t, lie_neg, adj_anticommute h x z _, neg_neg]

theorem pair_anticommutes (x y z t : G) :
    ⁅x, ⁅y, ⁅z, t⁆⁆⁆ = -⁅z, ⁅x, ⁅y, t⁆⁆⁆ := by
  rw [adj_product h x y _, adj_product h x y t, lie_neg, neg_neg,
    adj_anticommute h ⁅x, y⁆ z t, neg_neg]

/-- The product of two adjoints is itself an adjoint, since in
characteristic three the half of the bracket acts as its negative.
It both commutes and anticommutes with the third. -/
theorem adj_triple_zero (x y z t : G) : ⁅x, ⁅y, ⁅z, t⁆⁆⁆ = 0 := by
  have e := pair_anticommutes h x y z t
  rw [← pair_commutes h x y z t] at e
  have e' := eq_neg_iff_add_eq_zero.mp e
  rw [twice_adj h x y _] at e'
  rw [adj_product h, e', neg_zero]

theorem class_three (x y z t : G) : ⁅⁅⁅x, y⁆, z⁆, t⁆ = 0 := by
  rw [← lie_skew _ t, ← lie_skew _ z, lie_neg, adj_triple_zero h, neg_zero, neg_zero]

theorem pair_pair (x y z t : G) : ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := by
  rw [adj_product h, class_three h, neg_zero]

theorem right_triple (x y z t : G) : ⁅x, ⁅⁅y, z⁆, t⁆⁆ = 0 := by
  rw [← lie_skew x _, class_three h, neg_zero]

#print axioms char_three
#print axioms class_three
#print axioms pair_pair

end IU.Root.Ch17.JointGroups.Boundary.LieEngel
