import IU1077Displacement
import IU1077Probe

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G K : Type} [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

def peak (w : Lp ℂ 2 (skewMeasure G K)) (p : Pair G) (k : K) := 1/2 < ‖w (p,k)‖

def uniquePeaks (w : Lp ℂ 2 (skewMeasure G K)) : Set (Pair G) :=
  {p | ∃! k, peak w p k}

omit [Group K] [Countable K] [MeasurableSingletonClass K] in
theorem measurable_peak (w : Lp ℂ 2 (skewMeasure G K)) (k : K) :
    MeasurableSet {p | peak w p k} :=
  measurableSet_lt measurable_const
    (((Lp.stronglyMeasurable w).measurable.comp measurable_prodMk_right).norm)

omit [Group K] [MeasurableSingletonClass K] in
theorem measurable_unique (w : Lp ℂ 2 (skewMeasure G K)) :
    MeasurableSet (uniquePeaks w) := by
  unfold uniquePeaks ExistsUnique
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply (measurable_peak w k).inter
  change MeasurableSet {p | ∀ j, peak w p j → j = k}
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply (measurable_peak w j).imp
  by_cases hj : j = k <;> simp [hj]

omit [Countable K] [MeasurableSingletonClass K] in
theorem bad_row (w : Lp ℂ 2 (skewMeasure G K)) (p : Pair G) (hp : p ∉ uniquePeaks w) :
    ∃ k : K, 1/2 ≤ ‖(if k = 1 then (1 : ℂ) else 0) - w (p,k)‖ := by
  by_contra! h
  apply hp
  refine ⟨1,?_,?_⟩
  · have hx := h 1
    rw [ite_eq_left rfl] at hx
    have hy := le_trans (le_abs_self _) (abs_norm_sub_norm_le (1 : ℂ) (w (p,1)))
    rw [norm_one] at hy
    unfold peak
    linarith
  intro j hj
  by_contra hj'
  have hx := h j
  rw [ite_eq_right hj',zero_sub,norm_neg] at hx
  exact (lt_asymm hx hj)

/-- If the invariant vector is close to the identity sheet, a positive
measure set of rows has a unique entry above the threshold. -/
theorem peaks_positive (w : Lp ℂ 2 (skewMeasure G K)) (hw : ‖start G K - w‖ < 1/2) :
    pairs G (uniquePeaks w) ≠ 0 := by
  intro h
  let R := (uniquePeaks w)ᶜ
  have mr : MeasurableSet R := (measurable_unique w).compl
  have hr : pairs G R = 1 := by
    unfold R
    rw [measure_compl (measurable_unique w) (measure_ne_top _ _),h,
      tsub_zero,measure_univ]
  let P (p : Pair G) (k : K) :=
    p ∈ R → 1/2 ≤ ‖(if k = 1 then (1 : ℂ) else 0) - w (p,k)‖
  have mp (k : K) : MeasurableSet {p | P p k} :=
    mr.imp (measurableSet_le measurable_const
      (measurable_const.sub ((Lp.stronglyMeasurable w).measurable.comp
        measurable_prodMk_right)).norm)
  have ex (p : Pair G) : ∃ k : K, P p k := by
    by_cases hp : p ∈ R
    · obtain ⟨k,hk⟩ := bad_row w p hp
      exact ⟨k,fun _ => hk⟩
    exact ⟨1,fun he => (hp he).elim⟩
  obtain ⟨f,mf,hf⟩ := select_borel P mp ex
  have mf' : Measurable f := measurable_to_countable' mf
  have ms := graph_measurable mr mf'
  have hm : skewMeasure G K (graphOver R f) = 1 := (graph_measure mr mf').trans hr
  have hn := hm.trans_ne ENNReal.one_ne_top
  let u := indicatorConstLp 2 ms hn (1 : ℂ)
  have hu : ‖u‖^2 = 1 := (ind_norm ms hn).trans (by rw [measureReal_def,hm,ENNReal.toReal_one])
  have uae : (⇑u) =ᵐ[skewMeasure G K] (graphOver R f).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hle : ‖u‖ ≤ 2 * ‖start G K - w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [uae,Lp.coeFn_sub (start G K) w,start_ae] with q hq hs ht
    rw [hq,hs,Pi.sub_apply,ht]
    by_cases hm' : q ∈ graphOver R f
    · rw [indicator_of_mem hm',norm_one]
      obtain ⟨p,k⟩ := q
      obtain ⟨hp,hk⟩ := hm'
      change k = f p at hk
      subst k
      exact (by linarith [hf p hp] :
        (1 : ℝ) ≤ 2 * ‖(if f p = 1 then (1 : ℂ) else 0) - w (p,f p)‖)
    rw [indicator_of_notMem hm',norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg u]

end
end IU1077
