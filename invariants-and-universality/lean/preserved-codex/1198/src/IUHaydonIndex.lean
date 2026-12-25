import IUHaydonSchedule
import Mathlib.SetTheory.Cardinal.Regular

/-! The first uncountable ordinal as an index type in the same universe
as the compact spaces. Its strict initial segments are countable. -/

open Set Cardinal
open scoped Ordinal

namespace Haydon

abbrev Index : Type := (ω₁ : Ordinal.{0}).ToType

theorem mk_index : #Index = ℵ₁ := by
  rw [Index, mk_toType, Ordinal.card_omega]

instance indexUncountable : Uncountable Index := by
  rw [← aleph0_lt_mk_iff, mk_index]
  exact aleph0_lt_aleph_one

instance indexCountableIio (i : Index) : Countable (Iio i) := by
  rw [← mk_le_aleph0_iff, ← lt_aleph_one_iff, ← mk_index]
  apply Cardinal.mk_Iio_lt
  rw [mk_index, ord_aleph, Ordinal.type_toType]

instance indexNoMaxOrder : NoMaxOrder Index := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (isSuccLimit_omega 1).isSuccPrelimit

-- ToType already has WellFoundedLT. Use its least element.
noncomputable instance indexOrderBot : OrderBot Index :=
  WellFoundedLT.toOrderBot Index

theorem exists_calendar (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Nonempty ((Index × BorelCode) ↪ Index) := by
  obtain ⟨f⟩ := exists_code_schedule ch
  let e : CountableStage ≃ Index := Ordinal.ToType.mk.toEquiv
  exact ⟨Function.Embedding.congr (Equiv.prodCongr e (Equiv.refl _)) e f⟩

theorem countable_calendar (c : (Index × BorelCode) ↪ Index) (i : Index) :
    Countable {r : Index × BorelCode // c r ≤ i} := by
  have h : (Iic i).Countable := by
    rw [← Iio_insert]
    exact (indexCountableIio i).to_set.insert _
  let _ := h.to_subtype
  let f : {r : Index × BorelCode // c r ≤ i} → Iic i := fun r => ⟨c r.1, r.2⟩
  exact Function.Injective.countable (f := f) fun _ _ he =>
    Subtype.ext (c.injective (Subtype.mk.inj he))

/-- Every countable collection of stages lies strictly below a single stage. -/
theorem countable_bounded (S : Set Index) (h : S.Countable) :
    ∃ i : Index, ∀ j ∈ S, j < i := by
  let _ := h.to_subtype
  let e : CountableStage ≃o Index := Ordinal.ToType.mk
  let f : S → Ordinal.{0} := fun j => (e.symm j.1).1
  have hb : (⨆ j, f j) < ω₁ :=
    Ordinal.iSup_lt_omega_one fun j => (e.symm j.1).2
  obtain ⟨i, hi⟩ := exists_gt (e ⟨⨆ j, f j, hb⟩)
  refine ⟨i, fun j hj => lt_of_le_of_lt ?_ hi⟩
  rw [← e.symm_apply_le]
  exact Ordinal.le_iSup f ⟨j, hj⟩

#print axioms mk_index
#print axioms indexUncountable
#print axioms indexCountableIio
#print axioms indexNoMaxOrder
#print axioms indexOrderBot
#print axioms exists_calendar
#print axioms countable_calendar
#print axioms countable_bounded

end Haydon
