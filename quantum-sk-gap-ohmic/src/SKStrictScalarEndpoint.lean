module
public import SKScalarContactVariation
public import SKScalarTerminalResponse
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ProbabilityTheory
namespace SK.ScalarCascade

/-- The exact pure-SK arithmetic after integrating the source's
    mixed-current comparison (Ch6 line 180 onward). The physical
    convolution estimates remain the explicitly named inputs. -/
theorem strict_mixed_response_cap {χ d b aR : ℝ} {u : ℝ→ℝ}
    (hχ₀ : 0≤χ) (hχ : χ<1) (hd : 0≤d) (hb : 0≤b) (haR : aR≤1)
    (hsmall : χ*b<(1-χ)^2) (hforward : d≤χ*aR*(d+b))
    (hpoint : ∀ x, u x≤χ+χ*(d+b)*u x) :
    ∃ L : ℝ, 0≤L ∧ L<1 ∧ ∀ x, u x≤L := by
  have hδ : 0<1-χ := sub_pos.mpr hχ
  have hd1 : d≤χ*(d+b) := hforward.trans
    (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left haR hχ₀)
      (add_nonneg hd hb))
  have hd2 : d≤χ*b/(1-χ) := (le_div_iff₀ hδ).mpr (by linarith only [hd1,
    (show d*(1-χ)=d-χ*d by ring),(show χ*(d+b)=χ*d+χ*b by ring)])
  have hb' : d+b≤b/(1-χ) := by
    apply (le_div_iff₀ hδ).mpr
    have h := (le_div_iff₀ hδ).mp hd2
    linarith only [h,(show (d+b)*(1-χ)=d*(1-χ)+b-χ*b by ring)]
  have hStrict : χ*(d+b)<1-χ := by
    apply ((mul_le_mul_of_nonneg_left hb' hχ₀).trans_lt _)
    rw [← mul_div_assoc, div_lt_iff₀ hδ]
    simpa only [pow_two] using hsmall
  have hz : χ<1-χ*(d+b) := by linarith
  have hpos := hχ₀.trans_lt hz
  refine ⟨χ/(1-χ*(d+b)),div_nonneg hχ₀ hpos.le,(div_lt_iff₀ hpos).mpr (by simpa),?_⟩
  intro x
  apply (le_div_iff₀ hpos).mpr
  have hp := hpoint x
  linarith only [hp,(show u x*(1-χ*(d+b))=u x-χ*(d+b)*u x by ring)]

theorem start_slope_cap_from_quadratic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ→ℝ} (hu : MemLp u 2 μ) {β : ℝ} (hb : 0<β)
    (h : β^2*(∫ x,(u x)^2 ∂μ) ≤ 1) : (∫ x,u x ∂μ)≤1/β := by
  have hp : (∫ x,u x ∂μ)^2 ≤ (∫ x,(u x)^2 ∂μ) := by
    have hn := variance_nonneg (X:=u) (μ:=μ)
    rw [variance_eq_sub hu] at hn
    exact sub_nonneg.mp hn
  have hp' := (mul_le_mul_of_nonneg_left hp (sq_nonneg β)).trans h
  apply (le_div_iff₀ hb).mpr
  by_contra! hL
  have hg : 1<(β*(∫ x,u x ∂μ))^2 := by
    have hn : 1<β*(∫ x,u x ∂μ) := by simpa only [mul_comm] using hL
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0< β*(∫ x,u x ∂μ)+1 by linarith)]
  rw [mul_pow] at hg
  exact hg.not_ge hp'

theorem strict_pure_accumulation {S : ℝ→ℝ} {T : Set ℝ} {q : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ→ℝ}
    (hu : Integrable (fun x=>(u x)^2) μ) {β U : ℝ} (hb : 0<β) (hU : 0≤U) (hs : U<1)
    (hcap : ∀ᵐ x ∂μ, |u x|≤U/β) (hT : UniqueDiffWithinAt ℝ T q) (he : S q=q)
    (hc : ∀ t∈T,S t=t)
    (hD : HasDerivWithinAt S (β^2*(∫ x,(u x)^2 ∂μ)) T q) :
    False := by
  have eq := accumulated_contact_slope hT he hc hD
  have hL : (∫ x,(u x)^2 ∂μ) ≤ (U/β)^2 := by
    refine (integral_mono_ae hu (integrable_const ((U/β)^2)) ?_).trans_eq (by simp)
    filter_upwards [hcap] with x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
  have hm := mul_le_mul_of_nonneg_left hL (sq_nonneg β)
  rw [eq,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')] at hm
  nlinarith only [hm,mul_pos (sub_pos.mpr hs) (show 0<U+1 by linarith)]

section ActualMonotonicity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M A : Ω→ℝ} {B : ℝ}

/-- Unconditional nonnegative one-site slope of the exact tilted
    loop mean. The upper strict bound still requires the genuine
    physical response comparison, not this generic variance fact. -/
theorem terminal_mean_nonnegative_slope (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    0≤deriv (terminalMean μ M A s) x := by
  let g := fun p=>x*M p+A p-s*(M p)^2/2
  let ν := μ.tilted g
  have hp : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (terminal_param_integrable hM hA hcap hB s x)
  have hm : MemLp M 2 ν := MemLp.of_bound hM.aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by simpa only [Real.norm_eq_abs] using hcap p)
  have hEq (k : ℕ) : (∫ p,(M p)^k ∂ν) =
      terminalMoment μ M A s k x / terminalMass μ M A s x := by
    change (∫ p,(M p)^k ∂μ.tilted g) = _
    rw [integral_tilted]
    simp_rw [smul_eq_mul,div_mul_eq_mul_div,integral_div]
    rfl
  have h := variance_nonneg (X:=M) (μ:=ν)
  rw [variance_eq_sub hm] at h
  change 0 ≤ (∫ p,(M p)^2 ∂ν)-(∫ p,M p ∂ν)^2 at h
  rw [hEq 2,show (∫ p,M p ∂ν)=(∫ p,(M p)^1 ∂ν) by simp,hEq 1] at h
  rw [(terminal_mean_deriv hM hA hcap hB s x).deriv]
  exact h

theorem terminal_mean_monotone (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s : ℝ) :
    Monotone (terminalMean μ M A s) := by
  apply monotone_of_deriv_nonneg
  · exact fun x=>(terminal_mean_deriv hM hA hcap hB s x).differentiableAt
  · exact fun x=>terminal_mean_nonnegative_slope hM hA hcap hB s x

end ActualMonotonicity
end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.strict_mixed_response_cap
#print axioms SK.ScalarCascade.start_slope_cap_from_quadratic
#print axioms SK.ScalarCascade.strict_pure_accumulation
#print axioms SK.ScalarCascade.terminal_mean_monotone
