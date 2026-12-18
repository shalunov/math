module

public import Paper3.Blocks
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter RealInnerProductSpace
namespace Paper3.FrozenUpper
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centred mean-square identity for actual Hilbert-valued features; no stationarity is used. -/
theorem variance_mean {v : Ω → E} (hv : Integrable v μ)
    (h₂ : Integrable (fun x => ‖v x‖^2) μ) :
    (∫ x, ‖v x - ∫ t, v t ∂μ‖^2 ∂μ) = (∫ x, ‖v x‖^2 ∂μ) - ‖∫ t, v t ∂μ‖^2 := by
  let z := ∫ t, v t ∂μ
  have he (x : Ω) : ‖v x-z‖^2 = ‖v x‖^2 - 2*(innerSL ℝ z) (v x) + ‖z‖^2 := by
    rw [norm_sub_sq_real, real_inner_comm z (v x), innerSL_apply_apply]
  have hi := ((innerSL ℝ z).integrable_comp hv).const_mul 2
  change (∫ x, ‖v x-z‖^2 ∂μ) = _
  simp_rw [he]
  change (∫ x, ((fun x => ‖v x‖^2) - fun x => 2 * (innerSL ℝ z) (v x)) x + ‖z‖^2 ∂μ) = _
  rw [integral_add (h₂.sub hi) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub h₂ hi,integral_const_mul,
    ContinuousLinearMap.integral_comp_comm _ hv,integral_const,probReal_univ,one_smul]
  change _ - 2*(innerSL ℝ z) z + _ = _ - ‖z‖^2
  rw [innerSL_apply_apply,real_inner_self_eq_norm_sq]
  ring

theorem unit_variance {v : Ω → E} (hv : Integrable v μ) (hunit : ∀ᵐ x ∂μ, ‖v x‖=1) :
    (∫ x, ‖v x - ∫ t, v t ∂μ‖^2 ∂μ) = 1 - ‖∫ t, v t ∂μ‖^2 := by
  have he : (fun x => ‖v x‖^2) =ᵐ[μ] fun _ => (1:ℝ) :=
    hunit.mono fun x hx => by change ‖v x‖^2 = 1; rw [hx,one_pow]
  rw [variance_mean hv ((integrable_const _).congr he.symm),integral_congr_ae he]
  simp

theorem mean_norm_sq_le {v : Ω → E} (hv : Integrable v μ)
    (h₂ : Integrable (fun x => ‖v x‖^2) μ) :
    ‖∫ t, v t ∂μ‖^2 ≤ ∫ t, ‖v t‖^2 ∂μ := by
  have h := integral_nonneg (μ:=μ) (f:=fun x => ‖v x - ∫ t, v t ∂μ‖^2) (fun x => sq_nonneg _)
  rw [variance_mean hv h₂] at h
  linarith

theorem block_mean_control {ν : Measure Ω} [IsProbabilityMeasure ν] {v : Ω → E} {z : E} {M : ℕ}
    (hv : Integrable v ν) (h₂ : Integrable (fun x => ‖v x-z‖^2) ν)
    {e : ℝ} (he : (∫ x, ‖v x-z‖^2 ∂ν) ≤ (M:ℝ)*e) :
    ‖(∫ x, v x ∂ν)-z‖ ≤ Real.sqrt ((M:ℝ)*e) := by
  have hi := mean_norm_sq_le (hv.sub (integrable_const z)) h₂
  change ‖∫ t, v t-z ∂ν‖^2 ≤ ∫ t, ‖v t-z‖^2 ∂ν at hi
  rw [integral_sub hv (integrable_const z),integral_const,probReal_univ,one_smul] at hi
  exact Real.le_sqrt_of_sq_le (hi.trans he)

/-- A real-valued Markov bound for a second moment, so that subsequent union bounds use real probabilities. -/
theorem cut_markov {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable (fun x => (f x)^2) μ)
    (hfn : ∀ x, 0 ≤ f x) {e : ℝ} (he : (∫ x, (f x)^2 ∂μ) ≤ e)
    {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < f x} ≤ e/r^2 := by
  have hs : MeasurableSet {x | r < f x} := measurableSet_lt measurable_const hf
  let s := {x | r < f x}
  have hb : (∫ x in s, r^2 ∂μ) ≤ ∫ x in s, (f x)^2 ∂μ :=
    setIntegral_mono_on (integrableOn_const) hi.integrableOn hs
      (fun x hx => pow_le_pow_left₀ hr.le hx.le 2)
  have hc : (∫ x in s, (f x)^2 ∂μ) ≤ ∫ x, (f x)^2 ∂μ := by
    exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => sq_nonneg _) hi
  rw [setIntegral_const,smul_eq_mul] at hb
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith [hb.trans (hc.trans he)])

theorem simultaneous_cuts {M : ℕ} (F : Fin M → Ω → ℝ) (hm : ∀ j, Measurable (F j))
    (hn : ∀ j x, 0 ≤ F j x)
    (hi : ∀ j, Integrable (fun x => (F j x)^2) μ)
    {e r : ℝ} (hr : 0 < r) (he : ∀ j, (∫ x, (F j x)^2 ∂μ) ≤ e) :
    1-(M:ℝ)*(e/r^2) ≤ μ.real {x | ∀ j, F j x ≤ r} := by
  let bad := fun j : Fin M => {x | r < F j x}
  have hbm : MeasurableSet (⋃ j, bad j) := MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hm j)
  have hbad : μ.real (⋃ j, bad j) ≤ (M:ℝ)*(e/r^2) := by
    apply (measureReal_iUnion_fintype_le bad).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun j _ => cut_markov (hm j) (hi j) (hn j) (he j) hr))
  have heq : (⋃ j, bad j)ᶜ = {x | ∀ j, F j x ≤ r} := by
    ext x; simp [bad,not_lt]
  have hh := measureReal_add_measureReal_compl (μ:=μ) hbm
  rw [heq,probReal_univ] at hh
  linarith

/-- One rotation supplies all cut points. No independence assumption occurs. -/
theorem good_rotations [MeasurableSpace E] [BorelSpace E] {M : ℕ} (σ : Fin M → Ω ≃ᵐ Ω) (hσ : ∀ j, MeasurePreserving (σ j) μ μ)
    (v : Ω → E) (hv : Measurable v) {z : E} {e : ℝ} (he0 : 0 < e)
    (hi : Integrable (fun x => ‖v x-z‖^2) μ)
    (he : (∫ x, ‖v x-z‖^2 ∂μ) ≤ e) :
    1-(M:ℝ)*Real.sqrt e ≤ μ.real {x | ∀ j, ‖v (σ j x)-z‖ ≤ Real.sqrt (Real.sqrt e)} := by
  let r := Real.sqrt (Real.sqrt e)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₂ : r^2 = Real.sqrt e := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hrdiv : e/(r^2) = Real.sqrt e := by
    rw [hr₂,div_eq_iff (Real.sqrt_pos.2 he0).ne']
    nlinarith [Real.sq_sqrt he0.le]
  have h := simultaneous_cuts (e:=e) (μ:=μ) (fun j x => ‖v (σ j x)-z‖)
    (fun j => ((continuous_id.sub continuous_const).norm.measurable.comp (hv.comp (σ j).measurable))) (fun _ _ => norm_nonneg _)
    (fun j => by simpa [Function.comp_def] using
      (show Integrable (fun x => ‖v x-z‖^2) (Measure.map (σ j) μ) by rwa [(hσ j).map_eq]).comp_measurable (σ j).measurable) hr
    (fun j => by simpa only [(hσ j).integral_comp' (fun x => ‖v x-z‖^2)] using he)
  simpa only [hrdiv] using h

theorem all_endpoint_tests {M : ℕ} (means cuts : Fin M → E) (right : Fin M → Fin M) (z : E)
    {d r : ℝ} (hm : ∀ j, ‖means j-z‖ ≤ d) (hc : ∀ j, ‖cuts j-z‖ ≤ r) :
    ∀ j, ‖means j-cuts j‖ ≤ d+r ∧ ‖means j-cuts (right j)‖ ≤ d+r := by
  intro j
  have h (k : Fin M) : ‖means j-cuts k‖ ≤ d+r := by
    rw [show means j-cuts k = (means j-z)+(z-cuts k) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hm j) (by simpa [norm_sub_rev] using hc k))
  exact ⟨h j,h (right j)⟩

#print axioms unit_variance
#print axioms block_mean_control
#print axioms good_rotations
#print axioms all_endpoint_tests
end Paper3.FrozenUpper
