import IU1077Skew

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

def graphOver {G K : Type} (S : Set (Pair G)) (f : Pair G → K) :=
  {q : Pair G × K | q.1 ∈ S ∧ q.2 = f q.1}

omit [Group G] [Group K] in
theorem graph_measurable {S : Set (Pair G)} (ms : MeasurableSet S)
    {f : Pair G → K} (mf : Measurable f) : MeasurableSet (graphOver S f) :=
  (measurable_fst ms).inter (measurableSet_eq_fun measurable_snd (mf.comp measurable_fst))

omit [Group G] [Group K] in
theorem graph_measure {S : Set (Pair G)} (ms : MeasurableSet S)
    {f : Pair G → K} (mf : Measurable f) : skewMeasure G K (graphOver S f) = pairs G S := by
  rw [Measure.prod_apply (graph_measurable ms mf),← lintegral_indicator_one ms]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S
  · have he : Prod.mk p ⁻¹' graphOver S f = {f p} := by ext; simp [graphOver,hp]
    rw [he,count_singleton,indicator_of_mem hp]; rfl
  have he : Prod.mk p ⁻¹' graphOver S f = ∅ := by ext; simp [graphOver,hp]
  rw [he,measure_empty,indicator_of_notMem hp]

def sheet (G K : Type) [Group K] := graphOver (univ : Set (Pair G)) (fun _ => (1 : K))

theorem sheet_measurable (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : MeasurableSet (sheet G K) :=
  graph_measurable MeasurableSet.univ measurable_const

theorem sheet_mass (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : skewMeasure G K (sheet G K) = 1 :=
  (graph_measure MeasurableSet.univ measurable_const).trans measure_univ

def start (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : Lp ℂ 2 (skewMeasure G K) :=
  indicatorConstLp 2 (sheet_measurable G K) (by rw [sheet_mass]; exact ENNReal.one_ne_top) 1

omit [Group G] in
theorem start_ae : ∀ᵐ q ∂skewMeasure G K, start G K q = if q.2 = 1 then (1 : ℂ) else 0 := by
  have h : (⇑(start G K)) =ᵐ[skewMeasure G K] (sheet G K).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with q hq
  rw [hq]
  simp [Set.indicator,sheet,graphOver]

theorem ind_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (ms : MeasurableSet S) (hs : μ S ≠ ⊤) :
    ‖indicatorConstLp 2 ms hs (1 : ℂ)‖^2 = μ.real S := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow,Real.sq_sqrt measureReal_nonneg]

end
end IU1077
