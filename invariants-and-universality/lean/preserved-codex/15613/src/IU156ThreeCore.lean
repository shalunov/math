module
public import IU156GroupCollect

/-! Collecting modulo the third term in Theorem 15.6.1, p. 302. -/
@[expose] public section
open scoped commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupThree
noncomputable section
variable {G : Type u} [Group G] (S : Set G)

private theorem extend_first (y : G)
    (h : ∀ x ∈ S, ∀ z ∈ Subgroup.closure S, Commute z ⁅x,y⁆)
    (x) (hx : x ∈ Subgroup.closure S) :
    ∀ z ∈ Subgroup.closure S, Commute z ⁅x,y⁆ := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => intro z _; rw [commutatorElement_one_left]; exact Commute.one_right _
  | mul x t hx ht ih jh =>
    intro z hz
    rw [commutatorElement_mul_left_eq_conj_mul,(jh x hx).eq,mul_inv_cancel_right]
    exact (jh z hz).mul_right (ih z hz)
  | inv x hx ih =>
    intro z hz
    rw [commutatorElement_inv_left,← commutatorElement_inv,(ih x hx).inv_left.inv_right.eq,
      inv_mul_cancel_right]
    exact (ih z hz).inv_right

theorem class_two_closure (S : Set G)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ⁅⁅x,y⁆,z⁆ = 1) :
    ClassTwo (Subgroup.closure S) := by
  have h' (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ Subgroup.closure S) :
      Commute z ⁅x,y⁆ := by
    induction hz using Subgroup.closure_induction with
    | mem t ht => exact (commutatorElement_eq_one_iff_commute.mp (h x hx y hy t ht)).symm
    | one => exact Commute.one_left _
    | mul _ _ _ _ ih jh => exact ih.mul_left jh
    | inv _ _ ih => exact ih.inv_left
  have hs (y) (hy : y ∈ Subgroup.closure S) (x) (hx : x ∈ S)
      (z) (hz : z ∈ Subgroup.closure S) : Commute z ⁅x,y⁆ := by
    rw [← commutatorElement_inv]
    exact (extend_first S x (fun t ht => h' t ht x hx) y hy z hz).inv_right
  intro z x y
  exact Subtype.ext (extend_first S y.val (hs y.val y.property)
    x.val x.property z.val z.property).eq

#print axioms class_two_closure
end
end IU.Root.Ch17.JointGroups.Boundary.GroupThree
