module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.ENNReal.BigOperators

/-! Exact lifting of a coupling array on finite observable fibers to the ambient product. -/

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory ProbabilityTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]

@[expose] def fiber (a : X → I) (i : I) : Set X := a ⁻¹' {i}

omit [Fintype I] in
theorem measurableSet_fiber {a : X → I} (ha : Measurable a) (i : I) :
    MeasurableSet (fiber a i) := ha (MeasurableSet.singleton i)

@[expose] noncomputable def finiteLift (a : X → I) (b : Y → J) (μ : Measure X)
    (ν : Measure Y) (m : I → J → ℝ≥0∞) : Measure (X × Y) :=
  ∑ i, ∑ j, m i j • (ProbabilityTheory.cond μ (fiber a i)).prod
    (ProbabilityTheory.cond ν (fiber b j))

omit [Fintype I] [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
  [MeasurableSingletonClass J] in
private theorem left_nonzero (μ : Measure X) (a : X → I) (m : I → J → ℝ≥0∞)
    (hr : ∀ i, (∑ j, m i j) ≤ μ (fiber a i)) {i : I} {j : J} (hm : m i j ≠ 0) :
    μ (fiber a i) ≠ 0 := by
  intro hz
  have h : m i j ≤ ∑ k, m i k :=
    Finset.single_le_sum (f := fun k => m i k) (fun _ _ => bot_le) (Finset.mem_univ j)
  exact hm (le_antisymm (h.trans ((hr i).trans_eq hz)) bot_le)

omit [Fintype J] [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
  [MeasurableSingletonClass J] in
private theorem right_nonzero (ν : Measure Y) (b : Y → J) (m : I → J → ℝ≥0∞)
    (hc : ∀ j, (∑ i, m i j) ≤ ν (fiber b j)) {i : I} {j : J} (hm : m i j ≠ 0) :
    ν (fiber b j) ≠ 0 := by
  intro hz
  have h : m i j ≤ ∑ k, m k j :=
    Finset.single_le_sum (f := fun k => m k j) (fun _ _ => bot_le) (Finset.mem_univ i)
  exact hm (le_antisymm (h.trans ((hc j).trans_eq hz)) bot_le)

omit [Fintype I] in
private theorem cond_fiber_mass (μ : Measure X) [IsFiniteMeasure μ] {a : X → I}
    (ha : Measurable a) (i k : I) (h : μ (fiber a i) ≠ 0) :
    (ProbabilityTheory.cond μ (fiber a i)) (fiber a k) = if i = k then 1 else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simpa using cond_apply_self h (measure_ne_top μ (fiber a i))
  · have he : fiber a i ∩ fiber a k = ∅ := by
      ext x
      simp only [fiber, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.notMem_empty, iff_false]
      rintro ⟨hxi, hxk⟩
      exact hik (hxi.symm.trans hxk)
    rw [cond_apply (measurableSet_fiber ha i), he]
    simp [hik]

/-- Exact marginals of the finite-cell lift under arbitrary budget inequalities. -/
theorem finiteLift_marginals {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (m : I → J → ℝ≥0∞)
    (hr : ∀ i, (∑ j, m i j) ≤ μ (fiber a i))
    (hc : ∀ j, (∑ i, m i j) ≤ ν (fiber b j)) :
    (finiteLift a b μ ν m).map Prod.fst =
      (∑ i, (∑ j, m i j) • ProbabilityTheory.cond μ (fiber a i)) ∧
    (finiteLift a b μ ν m).map Prod.snd =
      (∑ j, (∑ i, m i j) • ProbabilityTheory.cond ν (fiber b j)) ∧
      ∀ i j, finiteLift a b μ ν m (fiber a i ×ˢ fiber b j) = m i j := by
  classical
  let U : I → Measure X := fun i => ProbabilityTheory.cond μ (fiber a i)
  let V : J → Measure Y := fun j => ProbabilityTheory.cond ν (fiber b j)
  have hfst (i : I) (j : J) :
      Measure.mapₗ Prod.fst (m i j • (U i).prod (V j)) = m i j • U i := by
    rw [map_smul, Measure.mapₗ_apply_of_measurable measurable_fst, Measure.map_fst_prod]
    by_cases h : m i j = 0
    · simp [h]
    · have hV : IsProbabilityMeasure (V j) := cond_isProbabilityMeasure (right_nonzero ν b m hc h)
      rw [hV.measure_univ, one_smul]
  have hsnd (i : I) (j : J) :
      Measure.mapₗ Prod.snd (m i j • (U i).prod (V j)) = m i j • V j := by
    rw [map_smul, Measure.mapₗ_apply_of_measurable measurable_snd, Measure.map_snd_prod]
    by_cases h : m i j = 0
    · simp [h]
    · have hU : IsProbabilityMeasure (U i) := cond_isProbabilityMeasure (left_nonzero μ a m hr h)
      rw [hU.measure_univ, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · change Measure.map Prod.fst (∑ i, ∑ j, m i j • (U i).prod (V j)) =
      ∑ i, (∑ j, m i j) • U i
    rw [← Measure.mapₗ_apply_of_measurable measurable_fst]
    simp_rw [map_sum, hfst, ← Finset.sum_smul]
  · change Measure.map Prod.snd (∑ i, ∑ j, m i j • (U i).prod (V j)) =
      ∑ j, (∑ i, m i j) • V j
    rw [Finset.sum_comm, ← Measure.mapₗ_apply_of_measurable measurable_snd]
    simp_rw [map_sum, hsnd, ← Finset.sum_smul]
  · intro k l
    have hterm (i : I) (j : J) :
        (m i j • (U i).prod (V j)) (fiber a k ×ˢ fiber b l) =
          if i = k ∧ j = l then m i j else 0 := by
      by_cases h : m i j = 0
      · simp [h]
      · have hU : U i (fiber a k) = if i = k then 1 else 0 :=
          cond_fiber_mass μ ha i k (left_nonzero μ a m hr h)
        have hV : V j (fiber b l) = if j = l then 1 else 0 :=
          cond_fiber_mass ν hb j l (right_nonzero ν b m hc h)
        rw [Measure.smul_apply, Measure.prod_prod, hU, hV]
        by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]
    change (∑ i, ∑ j, m i j • (U i).prod (V j)) (fiber a k ×ˢ fiber b l) = m k l
    simp only [Measure.finsetSum_apply, hterm, ite_and]
    have hinner (i : I) : (∑ j, if i = k then if j = l then m i j else 0 else 0) =
        if i = k then m i l else 0 := by
      by_cases hi : i = k <;> simp [hi]
    simp_rw [hinner]
    simp



/-- Exact ambient marginal and cell equalities, with no positivity assumption on any fiber. -/
theorem finiteLift_exact {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (m : I → J → ℝ≥0∞)
    (hr : ∀ i, (∑ j, m i j) = μ (fiber a i))
    (hc : ∀ j, (∑ i, m i j) = ν (fiber b j)) :
    (finiteLift a b μ ν m).map Prod.fst = μ ∧
      (finiteLift a b μ ν m).map Prod.snd = ν ∧
      ∀ i j, finiteLift a b μ ν m (fiber a i ×ˢ fiber b j) = m i j := by
  obtain ⟨hf, hs, hcell⟩ := finiteLift_marginals ha hb μ ν m
    (fun i => (hr i).le) (fun j => (hc j).le)
  simp_rw [hr] at hf
  simp_rw [hc] at hs
  exact ⟨hf.trans (sum_meas_smul_cond_fiber ha μ), hs.trans (sum_meas_smul_cond_fiber hb ν), hcell⟩

/-- An ambient lift of a real finite subplan, preserving cell masses and staying
below the original budget measures (not just below their observable pushforwards). -/
theorem finiteLift_real_subplan {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, (∑ j, p i j) ≤ μ.real (fiber a i))
    (hc : ∀ j, (∑ i, p i j) ≤ ν.real (fiber b j)) :
    ∃ γ : Measure (X × Y), γ.map Prod.fst ≤ μ ∧ γ.map Prod.snd ≤ ν ∧
      ∀ i j, γ.real (fiber a i ×ˢ fiber b j) = p i j := by
  let m : I → J → ℝ≥0∞ := fun i j => ENNReal.ofReal (p i j)
  have hμ (i : I) : (∑ j, m i j) ≤ μ (fiber a i) := by
    simp only [m]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp i j)]
    exact (ENNReal.ofReal_le_ofReal (hr i)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hν (j : J) : (∑ i, m i j) ≤ ν (fiber b j) := by
    simp only [m]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i j)]
    exact (ENNReal.ofReal_le_ofReal (hc j)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  obtain ⟨hf, hs, hcell⟩ := finiteLift_marginals ha hb μ ν m hμ hν
  refine ⟨finiteLift a b μ ν m, ?_, ?_, fun i j => ?_⟩
  · rw [hf]
    calc
      _ ≤ ∑ i, μ (fiber a i) • ProbabilityTheory.cond μ (fiber a i) :=
        Finset.sum_le_sum fun i _ => Measure.le_iff'.mpr fun s => by
          simp only [Measure.smul_apply, smul_eq_mul]
          exact mul_le_mul' (hμ i) le_rfl
      _ = μ := sum_meas_smul_cond_fiber ha μ
  · rw [hs]
    calc
      _ ≤ ∑ j, ν (fiber b j) • ProbabilityTheory.cond ν (fiber b j) :=
        Finset.sum_le_sum fun j _ => Measure.le_iff'.mpr fun s => by
          simp only [Measure.smul_apply, smul_eq_mul]
          exact mul_le_mul' (hν j) le_rfl
      _ = ν := sum_meas_smul_cond_fiber hb ν
  · rw [measureReal_def, hcell i j]
    exact ENNReal.toReal_ofReal (hp i j)

/-- Real coupling arrays, as produced by finite weighted transport, lift with the
same real cell masses. No division-by-zero hypothesis is imposed on the inputs. -/
theorem finiteLift_real_exact {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, (∑ j, p i j) = μ.real (fiber a i))
    (hc : ∀ j, (∑ i, p i j) = ν.real (fiber b j)) :
    ∃ γ : Measure (X × Y), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      ∀ i j, γ.real (fiber a i ×ˢ fiber b j) = p i j := by
  let m : I → J → ℝ≥0∞ := fun i j => ENNReal.ofReal (p i j)
  have hμ (i : I) : (∑ j, m i j) = μ (fiber a i) := by
    simp only [m]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp i j), hr i, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hν (j : J) : (∑ i, m i j) = ν (fiber b j) := by
    simp only [m]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i j), hc j, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  obtain ⟨hf, hs, hcell⟩ := finiteLift_exact ha hb μ ν m hμ hν
  refine ⟨finiteLift a b μ ν m, hf, hs, fun i j => ?_⟩
  rw [measureReal_def, hcell i j]
  exact ENNReal.toReal_ofReal (hp i j)

#print axioms finiteLift_exact
#print axioms finiteLift_real_exact
#print axioms finiteLift_real_subplan

end InvariantsUniversality.Transport.FiniteObservable
