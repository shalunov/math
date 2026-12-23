module
public import JointGroupsSortedCyclicBoundsExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section CardinalPalette
variable {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)

include ha hab in
theorem all_binary_tables_card (hpow : b ^ a = b) :
    Cardinal.mk (Array 2 a (Slot b)) ≤ b := by
  rw [Packing.Array,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le (ha.trans hab)))
    (slot_card_power ha 2)).trans_eq hpow

include ha hab in
theorem binary_palette_universal_of_full_power (hpow : b ^ a = b) : ArrayCover 2 a b (Slot b) 1 := by
  let hb := ha.trans hab
  let : Nonempty (Array 2 a (Slot b) × Slot a) := ⟨(fun _ => zeroSlot hb,zeroSlot ha)⟩
  let e := toOrdinalSlots (slot_card_pair hb (all_binary_tables_card ha hab hpow)
    ((Cardinal.mk_ord_toType a).trans_le hab))
  let d := Function.invFun e
  let U : Array 2 b (Slot b) := fun v => (d (v 0)).1 (fun i => (d (v i)).2)
  refine ⟨{U},by simp,fun T => ⟨U,Set.mem_singleton U,fun _ x => e (T,x),fun w => ?_⟩⟩
  change (d (e (T,w 0))).1 (fun i => (d (e (T,w i))).2) = T w
  have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  rw [hd]
  exact congrArg T (funext fun i => congrArg Prod.snd (hd (T,w i)))

include ha hab in
theorem binary_palette_collapse_at_power {δ : Cardinal.{u}} (h : b = 2 ^ δ) :
    ArrayNumber 2 a b (Slot b) = uniformBitNumber a b := by
  have hδ : ℵ₀ ≤ δ := by
    by_contra hh
    have he : (2 : Cardinal.{u}) ^ δ < ℵ₀ :=
      Cardinal.power_lt_aleph0 Cardinal.ofNat_lt_aleph0 (lt_of_not_ge hh)
    exact (not_lt_of_ge (ha.trans hab)) (by simpa only [h] using he)
  by_cases hle : δ ≤ a
  · have hpow : b ^ δ = b := by
      rw [h,← Cardinal.power_mul,Cardinal.mul_eq_self hδ]
    exact (color_arity_reductions (r:=2) le_rfl ha hab).1 δ hle hpow b
      (Cardinal.ofNat_lt_aleph0.le.trans (ha.trans hab)) h.le
  · have hpow : b ^ a = b := by
      rw [h,← Cardinal.power_mul,Cardinal.mul_eq_left hδ (le_of_not_ge hle)
        (ne_of_gt (Cardinal.aleph0_pos.trans_le ha))]
    let : Nonempty (Slot b) := slot_nonempty (ha.trans hab)
    have c := binary_palette_universal_of_full_power ha hab hpow
    have hP := (arrayCover_iff_number ha hab 1).mp c
    have lo : uniformBitNumber a b ≤ ArrayNumber 2 a b (Slot b) := by
      let p := ArrayNumber 2 a b (Slot b)
      have hp : (2 : Cardinal.{u}) ≤ Cardinal.mk (Slot b) :=
        Cardinal.ofNat_lt_aleph0.le.trans ((ha.trans hab).trans_eq (Cardinal.mk_ord_toType b).symm)
      exact (arrayCover_iff_number ha hab p).mp
        (array_bit_lower hp p ((arrayCover_iff_number ha hab p).mpr le_rfl))
    exact le_antisymm (hP.trans (uniformBitNumber_pos ha hab)) lo
end CardinalPalette

#print axioms binary_palette_collapse_at_power
end
end IU.Root.Ch17.JointGroups
