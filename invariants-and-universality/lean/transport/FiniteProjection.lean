module

public import FiniteLift
public import CompactQuantizer
import Mathlib.Basic.ENNReal.BigOperators

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]

/-- Inverse image of any finite collection of recorded values has the sum
of those fiber masses. -/
theorem measure_finite_pred (μ : Measure X) {a : X → I} (ha : Measurable a)
    (P : I → Prop) : μ (a ⁻¹' {i | P i}) = ∑ i, if P i then μ (fiber a i) else 0 := by
  classical
  let s : Finset I := Finset.univ.filter P
  have hU : (⋃ i ∈ s, fiber a i) = a ⁻¹' {i | P i} := by
    ext x
    simp [s, fiber]
  have hdis : Set.PairwiseDisjoint (↑s : Set I) (fiber a) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr <| fun x hx hy => hij (hx.symm.trans hy)
  rw [← hU, measure_biUnion_finset hdis (fun i _ => measurableSet_fiber ha i)]
  simp [s, Finset.sum_filter]

@[expose] def pairObs (a : X → I) (b : Y → J) (z : X × Y) : I × J :=
  (a z.1, b z.2)

omit [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
theorem measurable_pairObs {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b) :
    Measurable (pairObs a b) := (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)

omit [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
  [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
theorem fiber_pairObs (a : X → I) (b : Y → J) (i : I) (j : J) :
    fiber (pairObs a b) (i, j) = fiber a i ×ˢ fiber b j := by
  ext z
  simp [fiber, pairObs, Prod.mk.injEq]

theorem isFiniteMeasure_of_map_fst {γ : Measure (X × Y)} {μ : Measure X} [IsFiniteMeasure μ]
    (hfst : γ.map Prod.fst = μ) : IsFiniteMeasure γ := by
  constructor
  have h := Measure.map_apply (μ := γ) measurable_fst MeasurableSet.univ
  rw [hfst, Set.preimage_univ] at h
  rw [← h]
  exact measure_lt_top μ _

/-- The cell matrix of an ambient coupling has exactly the observed budgets.
The statement is valid for arbitrary measurable spaces. -/
theorem finiteProjection_real {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} {γ : Measure (X × Y)}
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν) :
    (∀ i, ∑ j, γ.real (fiber a i ×ˢ fiber b j) = μ.real (fiber a i)) ∧
      (∀ j, ∑ i, γ.real (fiber a i ×ˢ fiber b j) = ν.real (fiber b j)) := by
  classical
  have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hfst
  have hab := measurable_pairObs ha hb
  constructor
  · intro i
    have h := measure_finite_pred γ hab (fun z => z.1 = i)
    change γ (Prod.fst ⁻¹' fiber a i) =
      ∑ z, if z.1 = i then γ (fiber (pairObs a b) z) else 0 at h
    rw [← Measure.map_apply measurable_fst (measurableSet_fiber ha i), hfst,
      Fintype.sum_prod_type] at h
    simp_rw [fiber_pairObs] at h
    have hinner (k : I) : (∑ j, if k = i then γ (fiber a k ×ˢ fiber b j) else 0) =
        if k = i then (∑ j, γ (fiber a k ×ˢ fiber b j)) else 0 := by
      by_cases hk : k = i <;> simp [hk]
    simp_rw [hinner] at h
    simp at h
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ← h]
  · intro j
    have h := measure_finite_pred γ hab (fun z => z.2 = j)
    change γ (Prod.snd ⁻¹' fiber b j) =
      ∑ z, if z.2 = j then γ (fiber (pairObs a b) z) else 0 at h
    rw [← Measure.map_apply measurable_snd (measurableSet_fiber hb j), hsnd,
      Fintype.sum_prod_type, Finset.sum_comm] at h
    simp_rw [fiber_pairObs] at h
    have hinner (l : J) : (∑ i, if l = j then γ (fiber a i ×ˢ fiber b l) else 0) =
        if l = j then (∑ i, γ (fiber a i ×ˢ fiber b l)) else 0 := by
      by_cases hl : l = j <;> simp [hl]
    simp_rw [hinner] at h
    simp at h
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ← h]

/-- The mass of a finite cell envelope is the sum of cell masses on the exact
hit predicate. No regularity of the underlying set is needed for this identity. -/
theorem measure_cellEnvelope {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (γ : Measure (X × Y)) (K : Set (X × Y)) :
    γ (cellEnvelope a b K) =
      ∑ i, ∑ j, if cellHits a b K i j then γ (fiber a i ×ˢ fiber b j) else 0 := by
  classical
  have h := measure_finite_pred γ (measurable_pairObs ha hb) (fun z => cellHits a b K z.1 z.2)
  change γ (cellEnvelope a b K) =
    ∑ z, if cellHits a b K z.1 z.2 then γ (fiber (pairObs a b) z) else 0 at h
  rw [Fintype.sum_prod_type] at h
  simpa only [fiber_pairObs] using h

theorem measureReal_cellEnvelope {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (γ : Measure (X × Y)) [IsFiniteMeasure γ] (K : Set (X × Y)) :
    γ.real (cellEnvelope a b K) =
      ∑ i, ∑ j, if cellHits a b K i j then γ.real (fiber a i ×ˢ fiber b j) else 0 := by
  classical
  have hfin (i : I) (j : J) :
      (if cellHits a b K i j then γ (fiber a i ×ˢ fiber b j) else 0) ≠ ∞ := by
    by_cases h : cellHits a b K i j <;> simp [h, measure_ne_top]
  simp only [measureReal_def]
  rw [measure_cellEnvelope ha hb]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hfin i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_sum (fun j _ => hfin i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : cellHits a b K i j <;> simp [h]

#print axioms finiteProjection_real
#print axioms measureReal_cellEnvelope

end InvariantsUniversality.Transport.FiniteObservable
