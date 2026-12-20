module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace SK

/-- The exact local bilateral Laplace uniqueness used in the
    no-escape test. Only a neighborhood of the temporal mean zero
    is used; the finite measures need not be probabilities. -/
theorem clone_local_laplace_unique (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t,Integrable (fun x=>Real.exp (t*x)) μ)
    (hν : ∀ t,Integrable (fun x=>Real.exp (t*x)) ν)
    (h : ∀ t∈Ioo (-1:ℝ) 1,mgf id μ t=mgf id ν t) : μ=ν := by
  have hu (μ : Measure ℝ) (hi : ∀ t,Integrable (fun x=>Real.exp (t*x)) μ) :
      integrableExpSet id μ=univ := by
    ext t
    simp only [integrableExpSet,mem_ofPred_eq,id_eq,mem_univ,iff_true]
    exact hi t
  have hAnalytic (μ : Measure ℝ) (hi : ∀ t,Integrable (fun x=>Real.exp (t*x)) μ) :
      AnalyticOnNhd ℂ (complexMGF id μ) univ := by
    simpa [hu μ hi] using (analyticOnNhd_complexMGF (X:=id) (μ:=μ))
  apply Measure.ext_of_complexMGF_id_eq
  have heq : Set.EqOn (complexMGF id μ) (complexMGF id ν) univ := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hAnalytic μ hμ) (hAnalytic ν hν)
      isPreconnected_univ (z₀:=0) (mem_univ _)
    rw [frequently_iff_seq_forall]
    let x (k : ℕ) : ℝ := 1/((k:ℝ)+2)
    have hx (k : ℕ) : x k∈Ioo (-1:ℝ) 1 := by
      have hp : 1<(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have h1 : 0<x k := one_div_pos.mpr (zero_lt_one.trans hp)
      exact ⟨by linarith,by
        change 1/((k:ℝ)+2)<1
        exact (div_lt_one (zero_lt_one.trans hp)).mpr hp⟩
    have hx0 : Tendsto x atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ)))
    refine ⟨fun k=>(x k:ℂ), ?_,fun k=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · change Tendsto (Complex.ofReal ∘ x) atTop (𝓝 (0:ℂ))
        simpa only [Complex.ofReal_zero] using ((Complex.continuous_ofReal.tendsto (0:ℝ)).comp hx0)
      · exact Eventually.of_forall (fun k=>by
          have ht : 0<x k := by dsimp [x]; positivity
          simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_eq_zero] using ht.ne')
    · rw [complexMGF_ofReal,complexMGF_ofReal,h (x k) (hx k)]
  exact funext fun z=>heq (mem_univ z)

theorem gaussian_upper_tail_shift {u y a : ℝ} {v : ℝ≥0} (h : u≤y) :
    gaussianReal u v (Ioi a)≤gaussianReal y v (Ioi a) := by
  have hh : (gaussianReal u v).map (·+(y-u))=gaussianReal y v := by
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  rw [← hh,Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono
  intro x hx
  change a<x at hx
  change a<x+(y-u)
  linarith

theorem gaussian_lower_tail_shift {u y a : ℝ} {v : ℝ≥0} (h : y≤u) :
    gaussianReal u v (Iio a)≤gaussianReal y v (Iio a) := by
  have hh : (gaussianReal u v).map (·+(y-u))=gaussianReal y v := by
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  rw [← hh,Measure.map_apply (by fun_prop) measurableSet_Iio]
  apply measure_mono
  intro x hx
  change x<a at hx
  change x+(y-u)<a
  linarith

theorem gaussian_tail_ne_zero {u a : ℝ} {v : ℝ≥0} (hv : v≠0) :
    gaussianReal u v (Ioi a)≠0 ∧ gaussianReal u v (Iio a)≠0 := by
  constructor <;> intro h
  · have hh := gaussianReal_absolutelyContinuous' u hv h
    rw [Real.volume_Ioi] at hh
    exact ENNReal.top_ne_zero hh
  · have hh := gaussianReal_absolutelyContinuous' u hv h
    rw [Real.volume_Iio] at hh
    exact ENNReal.top_ne_zero hh

theorem clone_density_set_bound {μ : Measure ℝ} {f : ℝ→ℝ} {K : Set ℝ} {c : ℝ}
    (hK : MeasurableSet K) (h : ∀ z∈K,f z≤c) :
    μ.withDensity (fun z=>ENNReal.ofReal (f z)) K ≤ ENNReal.ofReal c*μ K := by
  rw [withDensity_apply _ hK]
  calc
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal c ∂μ :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hK (fun z hz=>ENNReal.ofReal_le_ofReal (h z hz)))
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

/-- Source-faithful two-tail exclusion: a density disappearing in both
    Gaussian tails cannot be a positive multiple of any same-variance
    translated Gaussian. The proof uses tail order, not an assumed
    explicit Radon–Nikodym formula. -/
theorem clone_two_tail_excludes_gaussian {u y c : ℝ} {v : ℝ≥0} (hv : v≠0) (hc : 0<c)
    {f : ℝ→ℝ} (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) :
    (gaussianReal u v).withDensity (fun z=>ENNReal.ofReal (f z)) ≠
      ENNReal.ofReal c • gaussianReal y v := by
  intro he
  have hc2 : 0<c/2 := by positivity
  have hc' : ENNReal.ofReal (c/2)<ENNReal.ofReal c := by
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith,hc⟩
  rcases le_total u y with hy|hy
  · obtain ⟨a,ha⟩ := eventually_atTop.1 ((tendsto_order.1 htop).2 _ hc2)
    have hset := clone_density_set_bound (μ:=gaussianReal u v) (f:=f) (c:=c/2) measurableSet_Ioi
      (fun z hz=>(ha z (le_of_lt hz)).le)
    rw [he,Measure.smul_apply,smul_eq_mul] at hset
    have hshift := mul_le_mul_right (gaussian_upper_tail_shift (a:=a) (v:=v) hy) (ENNReal.ofReal c)
    have hlt := ENNReal.mul_lt_mul_left (gaussian_tail_ne_zero (u:=u) (a:=a) hv).1
      (measure_ne_top (gaussianReal u v) (Ioi a)) hc'
    exact (not_lt_of_ge (hshift.trans hset)) hlt
  · obtain ⟨a,ha⟩ := eventually_atBot.1 ((tendsto_order.1 hbot).2 _ hc2)
    have hset := clone_density_set_bound (μ:=gaussianReal u v) (f:=f) (c:=c/2) measurableSet_Iio
      (fun z hz=>(ha z (le_of_lt hz)).le)
    rw [he,Measure.smul_apply,smul_eq_mul] at hset
    have hshift := mul_le_mul_right (gaussian_lower_tail_shift (a:=a) (v:=v) hy) (ENNReal.ofReal c)
    have hlt := ENNReal.mul_lt_mul_left (gaussian_tail_ne_zero (u:=u) (a:=a) hv).2
      (measure_ne_top (gaussianReal u v) (Iio a)) hc'
    exact (not_lt_of_ge (hshift.trans hset)) hlt

/-- The exact Laplace equation of R102 is impossible once the
    conditional bridge density is bounded and disappears at both ends.
    The variance and the terminal normalizing coefficient are not
    replaced or fitted. -/
theorem clone_laplace_no_escape {u y c M : ℝ} {v : ℝ≥0} (hv : v≠0) (hc : 0<c) {f : ℝ→ℝ}
    (hM : ∀ z,f z≤M) (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    (hEq : ∀ m∈Ioo (-1:ℝ) 1,
      (∫ z,Real.exp (m*z) ∂(gaussianReal u v).withDensity (fun z=>ENNReal.ofReal (f z))) =
        c*Real.exp (y*m+(v:ℝ)*m^2/2)) : False := by
  let μ := (gaussianReal u v).withDensity (fun z=>ENNReal.ofReal (f z))
  let ν := ENNReal.ofReal c • gaussianReal y v
  let α := ENNReal.ofReal M • gaussianReal u v
  have hle : μ≤α := by
    unfold μ α
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z=>ENNReal.ofReal_le_ofReal (hM z))
  let _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hle univ) (by simp [α,Measure.smul_apply])⟩
  let _ : IsFiniteMeasure ν := ⟨by simp [ν,Measure.smul_apply]⟩
  have hμ (t : ℝ) : Integrable (fun z=>Real.exp (t*z)) μ :=
    ((integrable_exp_mul_gaussianReal (μ:=u) (v:=v) t).smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have hν (t : ℝ) : Integrable (fun z=>Real.exp (t*z)) ν :=
    (integrable_exp_mul_gaussianReal (μ:=y) (v:=v) t).smul_measure ENNReal.ofReal_ne_top
  have heq (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : mgf id μ t=mgf id ν t := by
    have h0 := hEq t ht
    change (∫ z,Real.exp (t*z) ∂μ)=_ at h0
    rw [mgf,mgf]
    change (∫ z,Real.exp (t*z) ∂μ)=(∫ z,Real.exp (t*z) ∂ν)
    rw [h0]
    unfold ν
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
    change c*Real.exp (y*t+(v:ℝ)*t^2/2)=c*mgf id (gaussianReal y v) t
    rw [mgf_id_gaussianReal]
  exact clone_two_tail_excludes_gaussian hv hc htop hbot
    (clone_local_laplace_unique μ ν hμ hν heq)


end SK
end
end
#print axioms SK.clone_local_laplace_unique
#print axioms SK.clone_two_tail_excludes_gaussian
#print axioms SK.clone_laplace_no_escape
