import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Boundedness on a Borel core for the comparison in Canonical-Equivalences,
lines 462–475. At a fixed vertex, exact ordinal rank slices are disjoint.
Omitting one countable rank simultaneously at all vertices bounds every
accessible subtree, since ranks below an attained rank are attained. -/

namespace SingleRows
open Set Function Filter MeasureTheory Ordinal

variable {A : Type} [Countable A] {X : Type*} [MeasurableSpace X]
  {R : X → A → A → Prop}

omit [Countable A] in
private theorem rank_le_children (r : A → A → Prop) (s : A) (ξ : Ordinal.{0}) :
    (∃ h : Acc r s, h.rank ≤ ξ) ↔
      ∀ t, r t s → ∃ h : Acc r t, h.rank < ξ := by
  constructor
  · rintro ⟨h, le⟩ t e
    exact ⟨h.inv e, (h.rank_lt_of_rel e).trans_le le⟩
  · intro ch
    have h : Acc r s := Acc.intro _ fun t e => (ch t e).choose
    refine ⟨h, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun t => Order.succ_le_iff.mpr (ch t t.property).choose_spec

omit [Countable A] [MeasurableSpace X] in
private theorem rank_lt_union (s : A) (ξ : Ordinal.{0}) :
    {x | ∃ h : Acc (R x) s, h.rank < ξ} =
      ⋃ η : Iio ξ, {x | ∃ h : Acc (R x) s, h.rank ≤ η.val} := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨h,lt⟩ => ⟨⟨h.rank,lt⟩,h,le_rfl⟩,
    fun ⟨η,h,le⟩ => ⟨h,le.trans_lt η.property⟩⟩

private theorem measurable_rank_le (m : ∀ t s, MeasurableSet {x | R x t s})
    (s : A) {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    MeasurableSet {x | ∃ h : Acc (R x) s, h.rank ≤ ξ} := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind ξ ih =>
    have eq : {x | ∃ h : Acc (R x) s, h.rank ≤ ξ} =
        ⋂ t, ({x | R x t s}ᶜ ∪ {x | ∃ h : Acc (R x) t, h.rank < ξ}) := by
      ext x
      simp only [mem_ofPred_eq, rank_le_children, mem_iInter, mem_union, mem_compl_iff,
        or_iff_not_imp_left, not_not]
    rw [eq]
    apply MeasurableSet.iInter
    intro t
    refine (m t s).compl.union ?_
    rw [rank_lt_union]
    let : Countable (Iio ξ) := (Cardinal.countable_Iio_of_lt_omega_one hξ).to_subtype
    exact MeasurableSet.iUnion fun η => ih η.val η.property t (η.property.trans hξ)

theorem measurable_rank_lt (m : ∀ t s, MeasurableSet {x | R x t s})
    (s : A) {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    MeasurableSet {x | ∃ h : Acc (R x) s, h.rank < ξ} := by
  rw [rank_lt_union]
  let : Countable (Iio ξ) := (Cardinal.countable_Iio_of_lt_omega_one hξ).to_subtype
  exact MeasurableSet.iUnion fun η => measurable_rank_le m s (η.property.trans hξ)

theorem measurable_rank_eq (m : ∀ t s, MeasurableSet {x | R x t s})
    (s : A) {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    MeasurableSet {x | ∃ h : Acc (R x) s, h.rank = ξ} := by
  have eq : {x | ∃ h : Acc (R x) s, h.rank = ξ} =
      {x | ∃ h : Acc (R x) s, h.rank ≤ ξ} \ {x | ∃ h : Acc (R x) s, h.rank < ξ} := by
    ext x
    constructor
    · rintro ⟨h,e⟩
      exact ⟨⟨h,e.le⟩,fun ⟨_,lt⟩ => e.ge.not_gt lt⟩
    · rintro ⟨⟨h,le⟩,n⟩
      exact ⟨h, le.antisymm (le_of_not_gt fun lt => n ⟨h,lt⟩)⟩
  rw [eq]
  exact (measurable_rank_le m s hξ).diff (measurable_rank_lt m s hξ)

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

private theorem countable_nonmeagre {ι : Type*} {D : ι → Set X}
    (m : ∀ i, MeasurableSet (D i)) (d : Pairwise (Disjoint on D)) :
    {i | ¬ IsMeagre (D i)}.Countable := by
  choose U ho he using fun i => (m i).residualEq_isOpen
  have dis : Pairwise (Disjoint on U) := by
    intro i j ne
    change Disjoint (U i) (U j)
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    apply not_isMeagre_of_isOpen ((ho i).inter (ho j)) (nonempty_iff_ne_empty.mpr hn)
    change (U i ∩ U j)ᶜ ∈ residual X
    filter_upwards [eventuallyEqSet_iff.mp (he i), eventuallyEqSet_iff.mp (he j)]
      with x hi hj
    exact fun h => disjoint_left.mp (d ne) (hi.mpr h.1) (hj.mpr h.2)
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := U)
    (fun _ _ _ _ ne => dis ne) (fun i _ => ho i) ?_
  intro i hi
  by_contra hn
  apply hi
  change (D i)ᶜ ∈ residual X
  filter_upwards [eventuallyEqSet_iff.mp (he i)] with x hx
  exact fun h => hn ⟨x, hx.mp h⟩

/-- One depth works simultaneously for all accessible vertices, in both
readings of typicality. This also covers parameters with a branch. -/
theorem typical_rank (m : ∀ t s, MeasurableSet {x | R x t s})
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ ξ : Ordinal.{0}, ξ < ω₁ ∧ ∃ S : Set X,
      MeasurableSet S ∧ S ∈ ae μ ∧ S ∈ residual X ∧
      ∀ x ∈ S, ∀ s, ∀ h : Acc (R x) s, h.rank < ξ := by
  let I := Iio (ω₁ : Ordinal.{0})
  let E (s : A) (i : I) := {x | ∃ h : Acc (R x) s, h.rank = i.val}
  have me (s : A) (i : I) : MeasurableSet (E s i) := measurable_rank_eq m s i.property
  have dis (s : A) : Pairwise (Disjoint on E s) := by
    intro i j ne
    exact disjoint_left.mpr fun _ ⟨_,hi⟩ ⟨_,hj⟩ => ne (Subtype.ext (hi.symm.trans hj))
  let bad := ⋃ s : A, ({i : I | 0 < μ (E s i)} ∪ {i : I | ¬ IsMeagre (E s i)})
  have hc : bad.Countable := countable_iUnion fun s =>
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (me s) (dis s)).union
      (countable_nonmeagre (me s) (dis s))
  obtain ⟨i,hi⟩ := (ne_univ_iff_exists_notMem bad).mp (by
    intro he
    rw [he, countable_univ_iff] at hc
    unfold I at hc
    rw [ToType.mk.toEquiv.countable_iff, ← Cardinal.mk_le_aleph0_iff,
      Cardinal.mk_toType, card_omega] at hc
    exact Cardinal.aleph0_lt_aleph_one.not_ge hc)
  have good (s : A) : μ (E s i) = 0 ∧ IsMeagre (E s i) :=
    ⟨nonpos_iff_eq_zero.mp (le_of_not_gt fun h => hi (mem_iUnion.mpr ⟨s,Or.inl h⟩)),
      Classical.byContradiction fun h => hi (mem_iUnion.mpr ⟨s,Or.inr h⟩)⟩
  refine ⟨i.val,i.property,⋂ s, (E s i)ᶜ,MeasurableSet.iInter fun s => (me s i).compl,
    countable_iInter_mem.mpr fun s => ?_,countable_iInter_mem.mpr fun s => (good s).2,?_⟩
  · rw [mem_ae_iff,compl_compl]
    exact (good s).1
  · intro x hx s h
    by_contra! le
    obtain ⟨t,ht,e⟩ := h.mem_range_rank_of_le le
    exact (mem_iInter.mp hx t) ⟨ht,e⟩

end SingleRows
