module
public import JointGroupsPrueferMatrixExact
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.Data.Rat.Encodable

@[expose] public section
open scoped Cardinal Classical DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem mk_direct_sum_le {I : Type u} {X : Type} [AddCommMonoid X] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) (hX : Cardinal.lift.{u} (Cardinal.mk X) ≤ b) :
    Cardinal.mk (⨁ _ : I, X) ≤ b := by
  have hm : Cardinal.mk (I × X) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.lift_id']
    exact (mul_le_mul' hI hX).trans_eq (Cardinal.mul_eq_self hb)
  let e : I × X ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hm.trans_eq (Cardinal.mk_ord_toType b).symm))
  have hi : Infinite b.ord.ToType := Cardinal.infinite_iff.mpr
    (hb.trans_eq (Cardinal.mk_ord_toType _).symm)
  calc
    Cardinal.mk (⨁ _ : I, X) = Cardinal.mk (I →₀ X) := Cardinal.mk_congr finsuppEquivDFinsupp.symm
    _ ≤ Cardinal.mk (Finset (I × X)) := Cardinal.mk_le_of_injective (Finsupp.graph_injective I X)
    _ ≤ Cardinal.mk (Finset b.ord.ToType) := Cardinal.mk_le_of_injective (Finset.map_injective e)
    _ = b := (Cardinal.mk_finset_of_infinite _).trans (Cardinal.mk_ord_toType _)

theorem mk_localized_le (p : ℕ) : Cardinal.mk (Lp p) ≤ ℵ₀ :=
  (Cardinal.mk_subtype_le _).trans Cardinal.mk_le_aleph0

theorem mk_primary_le (p : ℕ) (hp : p ≠ 0) : Cardinal.mk (Pp p) ≤ ℵ₀ :=
  (Cardinal.mk_le_of_surjective (localizedResidue_surjective p hp)).trans (mk_localized_le p)

theorem mk_matrix_group_le {p : ℕ} (hp : p ≠ 0) {I J : Type u} (r : I → J → CoherentScalars p)
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) (hJ : Cardinal.mk J ≤ b) :
    Cardinal.mk (MatrixGroup r) ≤ b := by
  have ha : Cardinal.lift.{u} (Cardinal.mk (Lp p)) ≤ b := by
    exact ((Cardinal.lift_le.mpr (mk_localized_le p))).trans
      (by rw [Cardinal.lift_aleph0]; exact hb)
  have hP : Cardinal.lift.{u} (Cardinal.mk (Pp p)) ≤ b := by
    exact ((Cardinal.lift_le.mpr (mk_primary_le p hp))).trans
      (by rw [Cardinal.lift_aleph0]; exact hb)
  have hl : Cardinal.mk (Rows p I) ≤ b := mk_direct_sum_le hb hI ha
  have hCol : Cardinal.lift.{u} (Cardinal.mk (Lp p × Lp p)) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.lift_mul]
    exact (mul_le_mul' ha ha).trans_eq (Cardinal.mul_eq_self hb)
  have hr : Cardinal.mk (Cols p J) ≤ b := mk_direct_sum_le hb hJ hCol
  let eq : MatrixGroup r ≃ (Rows p I × Cols p J) × Pp p :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr eq,Cardinal.mk_prod,Cardinal.lift_id',Cardinal.mk_prod,
    Cardinal.lift_id,Cardinal.lift_id]
  have hProd := (mul_le_mul' hl hr).trans_eq (Cardinal.mul_eq_self hb)
  exact (mul_le_mul' hProd hP).trans_eq (Cardinal.mul_eq_self hb)

#print axioms mk_matrix_group_le
end
end IU.Root.Ch17.JointGroups
