import PureDonor.PrintedPureBandTailPurity1173
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}


abbrev Charge (r : MeasurableSpace Ω) := FinitePositiveEventCharge (rawSigmaAlgebra r)
abbrev Event (r : MeasurableSpace Ω) := (rawSigmaAlgebra r).Event
def mass {r : MeasurableSpace Ω} (d : Charge r) := d.value ⟨univ, MeasurableSet.univ⟩

variable [r : MeasurableSpace Ω]

def Minor (d : Charge r) (v : Measure Ω) : Prop := ∀ E : Event r, v E.1 ≤ d.value E

/-- Give nonmeasurable sets unrestricted price. The resulting outer measure
is measurable on r by finite additivity of the original charge. -/
theorem max_ca (d : Charge r) : ∃ v : Measure Ω, Minor d v ∧ ∀ w, Minor d w → w ≤ v := by
  classical
  let f (s : Set Ω) := if h : MeasurableSet s then d.value ⟨s,h⟩ else ∞
  have eq {s : Set Ω} (h : MeasurableSet s) : f s = d.value ⟨s,h⟩ := dite_eq_left h
  have c : r ≤ (OuterMeasure.boundedBy f).caratheodory := by
    intro s hs
    apply OuterMeasure.boundedBy_caratheodory
    intro t
    by_cases ht : MeasurableSet t
    · rw [eq (ht.inter hs),eq (ht.diff hs),eq ht]
      let a : Event r := ⟨t ∩ s,ht.inter hs⟩
      let b : Event r := ⟨t \ s,ht.diff hs⟩
      have h : Disjoint a.1 b.1 := Set.disjoint_left.mpr fun _ u v => v.2 u.2
      rw [← d.add_disjoint a b h]
      apply le_of_eq
      exact congrArg d.value (Subtype.ext (inter_union_sdiff t s))
    · rw [show f t = ∞ from dite_eq_right ht]
      exact le_top
  refine ⟨(OuterMeasure.boundedBy f).toMeasure c,?_,?_⟩
  · intro E
    rw [toMeasure_apply _ c E.2]
    exact (OuterMeasure.boundedBy_le E.1).trans_eq (eq E.2)
  · intro w h
    have l : w.toOuterMeasure ≤ OuterMeasure.boundedBy f := by
      apply OuterMeasure.le_boundedBy.mpr
      intro s
      by_cases hs : MeasurableSet s
      · rw [eq hs]
        exact h ⟨s,hs⟩
      · rw [show f s = ∞ from dite_eq_right hs]
        exact le_top
    apply Measure.le_iff.mpr
    intro s hs
    rw [toMeasure_apply _ c hs]
    exact l s

theorem Minor.fin {d : Charge r} {v : Measure Ω} (h : Minor d v) : IsFiniteMeasure v :=
  ⟨(h ⟨univ,MeasurableSet.univ⟩).trans_lt d.finite_univ.lt_top⟩

def residue (d : Charge r) {v : Measure Ω} (h : Minor d v) : Charge r where
  value A := d.value A - v A.1
  empty := by rw [d.empty]; exact zero_tsub _
  finite_univ := ne_top_of_le_ne_top d.finite_univ tsub_le_self
  add_disjoint A B hd := by
    let := h.fin
    change d.value _ - v (A.1 ∪ B.1) = _
    rw [d.add_disjoint A B hd,measure_union hd B.2]
    apply (ENNReal.add_left_inj (show v A.1 + v B.1 ≠ ∞ by finiteness)).mp
    rw [tsub_add_cancel_of_le (add_le_add (h A) (h B)),add_add_add_comm,
      tsub_add_cancel_of_le (h A),tsub_add_cancel_of_le (h B)]

/-- The literal positive Yosida–Hewitt component on the given sigma algebra. -/
def PurePart (d s : Charge r) : Prop :=
  RawPurePositive s ∧ ∃ v : Measure Ω, ∀ E : Event r, d.value E = s.value E + v E.1

theorem decomposition (d : Charge r) : ∃ s, PurePart d s := by
  obtain ⟨v,h,max⟩ := max_ca d
  let := h.fin
  refine ⟨residue d h,?_,v,fun E => (tsub_add_cancel_of_le (h E)).symm⟩
  intro e he ca
  obtain ⟨w,hw⟩ := ca
  have k : Minor d (w+v) := by
    intro E
    rw [Measure.add_apply,hw E]
    exact (add_le_add_left (he E) _).trans_eq (tsub_add_cancel_of_le (h E))
  intro E
  rw [← hw E]
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right (measure_ne_top v E.1)).mp
    (by rw [zero_add]; exact max _ k E.1))


theorem component_eq {d s : Charge r} {v : Measure Ω} (h : Minor d v)
    (max : ∀ w, Minor d w → w ≤ v) (hs : PurePart d s) : s = residue d h := by
  obtain ⟨pure,w,eq⟩ := hs
  have k : Minor d w := fun E => (le_add_left le_rfl).trans_eq (eq E).symm
  let := k.fin
  let := h.fin
  have wv := max w k
  have u : Minor s (v-w) := by
    intro E
    rw [Measure.sub_apply E.2 wv]
    exact tsub_le_iff_right.mpr ((h E).trans_eq (eq E))
  have z := pure (rawBaseMeasureCharge (v-w)) u ⟨v-w,fun _ => rfl⟩
  have vw : v ≤ w := by
    apply Measure.le_iff.mpr
    intro A ha
    have e : (v-w) A = 0 := z ⟨A,ha⟩
    rw [Measure.sub_apply ha wv] at e
    exact tsub_eq_zero_iff_le.mp e
  have vw' := le_antisymm vw wv
  apply FinitePositiveEventCharge.ext_value
  intro A
  apply (ENNReal.add_left_inj (measure_ne_top v A.1)).mp
  change s.value A + v A.1 = d.value A - v A.1 + v A.1
  rw [tsub_add_cancel_of_le (h A),vw',← eq]

theorem unique_pure_part (d : Charge r) : ∃! s, PurePart d s := by
  obtain ⟨s,h⟩ := decomposition d
  obtain ⟨v,k,max⟩ := max_ca d
  exact ⟨s,h,fun _ ht => (component_eq k max ht).trans (component_eq k max h).symm⟩

def purePart (d : Charge r) := Classical.choose (decomposition d)
theorem purePart_spec (d : Charge r) : PurePart d (purePart d) :=
  Classical.choose_spec (decomposition d)

theorem PurePart.eq {d s : Charge r} (h : PurePart d s) : purePart d = s :=
  (unique_pure_part d).unique (purePart_spec d) h

theorem PurePart.le {d s : Charge r} (h : PurePart d s) (E : Event r) :
    s.value E ≤ d.value E := by
  obtain ⟨v,e⟩ := h.2
  exact (le_add_right le_rfl).trans_eq (e E).symm

end Lipecki2013
