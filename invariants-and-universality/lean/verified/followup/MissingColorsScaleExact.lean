module
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.Data.Fintype.Card

@[expose] public section
universe u

namespace InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

abbrev Label (k : Cardinal.{u}) := k.ord.ToType
noncomputable abbrev Rank (k : Cardinal.{u}) := k.ord.cof.ord.ToType

structure LabelScale (k : Cardinal.{u}) where
  bound : Rank k → Label k
  monotone : Monotone bound
  covering : ∀ x, ∃ j, x ≤ bound j

theorem label_card (k : Cardinal.{u}) : #(Label k) = k := mk_ord_toType _
theorem rank_card (k : Cardinal.{u}) : #(Rank k) = k.ord.cof := mk_ord_toType _

theorem exists_labelScale (k : Cardinal.{u}) : Nonempty (LabelScale k) := by
  classical
  obtain ⟨s, hs, ho⟩ := Ordinal.exists_ord_cof_eq (Label k)
  have hm : typeLT (Rank k) = typeLT s := by
    rw [ho, Ordinal.cof_toType]
    exact type_toType _
  let e : ((· < ·) : Rank k → Rank k → Prop) ≃r ((· < ·) : s → s → Prop) :=
    (Ordinal.type_eq.mp hm).some
  refine ⟨⟨fun i => (e i).val, ?_, ?_⟩⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (e.map_rel_iff.mpr hlt : (e i : s) < e j).le
    · rfl
  · intro x
    obtain ⟨y, hy, hxy⟩ := hs x
    exact ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩

abbrev Stage {k : Cardinal.{u}} (s : LabelScale k) (j : Rank k) :=
  Iic (s.bound j)

theorem stage_card_lt {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (s : LabelScale k) (j : Rank k) :
    #(Stage s j) < k := by
  let _ := Cardinal.noMaxOrder hk
  obtain ⟨b, hb⟩ := exists_gt (s.bound j)
  refine (Cardinal.mk_le_mk_of_subset (s := Iic (s.bound j)) (t := Iio b) ?_).trans_lt ?_
  · exact fun x hx => (show x ≤ s.bound j from hx).trans_lt hb
  · have h := Cardinal.mk_Iio_lt b (by rw [label_card]; exact (type_toType _).symm)
    exact h.trans_le (label_card k).le

theorem aleph0_lt_of_singular {k : Cardinal.{u}} (h : k.IsSingular) : ℵ₀ < k := by
  refine h.aleph0_le.lt_of_ne ?_
  intro he
  exact Cardinal.not_isSingular_aleph0 (he.symm ▸ h)

theorem stage_tuple_card_lt {k : Cardinal.{u}} (hk : k.IsSingular)
    {I : Type u} [Finite I] (s : LabelScale k) (j : Rank k) : #(I → Stage s j) < k := by
  have hi : #I < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr inferInstance
  have hst := stage_card_lt hk.aleph0_le s j
  let c := max #(Stage s j) ℵ₀
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id]
  exact ((Cardinal.power_le_power_right (le_max_left _ _)).trans
    (Cardinal.pow_le (le_max_right _ _) hi)).trans_lt
    (max_lt hst (aleph0_lt_of_singular hk))

end InvariantsUniversality.MissingColors

#print axioms InvariantsUniversality.MissingColors.exists_labelScale
#print axioms InvariantsUniversality.MissingColors.stage_tuple_card_lt
