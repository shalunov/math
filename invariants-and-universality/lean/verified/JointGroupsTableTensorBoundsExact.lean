module
public import JointGroupsTableTensorExact
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem le_countable_power (b : Cardinal.{u}) : b ≤ b ^ ℵ₀ :=
  Cardinal.self_le_power b (Cardinal.one_le_iff_pos.mpr Cardinal.aleph0_pos)

theorem countable_power_idempotent (b : Cardinal.{u}) : (b ^ ℵ₀) ^ ℵ₀ = b ^ ℵ₀ := by
  rw [← Cardinal.power_mul,Cardinal.aleph0_mul_aleph0]

theorem tableAxisL_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : TableCode (ULift.{u} Bool) b) :
    Cardinal.mk (TableAxisL H) ≤ b ^ ℵ₀ := by
  have hs : Cardinal.mk H.rows ≤ b := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)
  have hc := hb.trans (le_countable_power b)
  apply cyclicSum_card_le _ hc
  change Cardinal.mk ((ℕ → H.rows) × ℕ) ≤ _
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_nat,
    Cardinal.lift_aleph0]
  exact (mul_le_mul' (Cardinal.power_le_power_right hs) hc).trans_eq (Cardinal.mul_eq_self hc)

theorem tableAxisR_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : TableCode (ULift.{u} Bool) b) :
    Cardinal.mk (TableAxisR H) ≤ b := by
  have hs : Cardinal.mk H.cols ≤ b := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)
  apply cyclicSum_card_le _ hb
  change Cardinal.mk (H.cols × ℕ) ≤ _
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact (mul_le_mul' hs hb).trans_eq (Cardinal.mul_eq_self hb)

theorem tableAxisL_sequence_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (H : TableCode (ULift.{u} Bool) b) :
    Cardinal.mk (SequenceQuotient (TableAxisL H)) ≤ b ^ ℵ₀ :=
  (sequenceQuotient_card (tableAxisL_card hb H)).trans_eq (countable_power_idempotent b)

theorem tableAxisR_sequence_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (H : TableCode (ULift.{u} Bool) b) :
    Cardinal.mk (SequenceQuotient (TableAxisR H)) ≤ b ^ ℵ₀ :=
  sequenceQuotient_card (tableAxisR_card hb H)

theorem bits_card : Cardinal.mk (Bits.{u}) = 2 ^ ℵ₀ := by
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0,
    Cardinal.mk_uLift,Cardinal.mk_bool,Cardinal.lift_ofNat]

theorem bits_retract {D : Type u} [Zero D] (hD : Cardinal.mk D ≤ 2 ^ ℵ₀) :
    ∃ (code : D ↪ Bits.{u}) (read : Bits.{u} → D), Function.LeftInverse read code := by
  classical
  let e : D ↪ Bits.{u} := Classical.choice ((Cardinal.le_def _ _).mp (hD.trans_eq bits_card.symm))
  let f (x : Bits.{u}) : D := if a : x ∈ Set.range e then a.choose else 0
  refine ⟨e,f,?_⟩
  intro x
  have h : e x ∈ Set.range e := ⟨x,rfl⟩
  rw [show f (e x) = h.choose by unfold f; rw [dite_eq_left h]]
  exact e.injective h.choose_spec

#print axioms tableAxisL_sequence_card
#print axioms bits_retract
end
end IU.Root.Ch17.JointGroups
