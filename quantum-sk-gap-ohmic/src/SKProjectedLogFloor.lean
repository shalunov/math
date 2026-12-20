module
public import SKWeightedLog

@[expose] public section
noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped Classical
namespace SK
namespace ProjectedOverlap

variable {Ω : Type} [MeasurableSpace Ω]

/-- A direct Paley bound which only uses a positive mean-one random
weight and its second moment. -/
theorem half_weight_prevalence (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω→ℝ} (hM : Measurable Z) (hI : Integrable Z μ)
    (hS : Integrable (fun ω=>Z ω^2) μ)
    (hE : (∫ ω,Z ω ∂μ)=1) {C : ℝ} (hC : 0<C)
    (h₂ : (∫ ω,Z ω^2 ∂μ)≤C) :
    1/(4*C)≤μ.real {ω | (1/2:ℝ)≤Z ω} := by
  let E := {ω | (1/2:ℝ)≤Z ω}
  have hEmeas : MeasurableSet E := measurableSet_le measurable_const hM
  let Q (ω : Ω) := (1/2:ℝ)+Z ω^2/(4*C)
  let R := E.indicator (fun _ : Ω=>C)
  have hQ : Integrable Q μ := (integrable_const _).add (hS.div_const _)
  have hR : Integrable R μ := (integrable_const _).indicator hEmeas
  have hpoint (ω : Ω) : Z ω≤Q ω+R ω := by
    by_cases h : ω∈E
    · have hA : Z ω≤Z ω^2/(4*C)+C := by
        apply (mul_le_mul_iff_left₀ (show 0<4*C by positivity)).mp
        have he : (Z ω^2/(4*C)+C)*(4*C)=Z ω^2+4*C^2 := by field_simp [hC.ne']
        rw [he]
        nlinarith only [sq_nonneg (Z ω-2*C)]
      simp only [Q,R,Set.indicator_of_mem h]
      linarith only [hA]
    · have hn : Z ω<(1/2:ℝ) := lt_of_not_ge h
      simp only [Q,R,Set.indicator_of_notMem h,add_zero]
      exact hn.le.trans (le_add_of_nonneg_right
        (div_nonneg (sq_nonneg _) (by positivity)))
  have hm := integral_mono hI (hQ.add hR) hpoint
  change (∫ ω,Z ω ∂μ) ≤ ∫ ω,Q ω+R ω ∂μ at hm
  rw [hE,integral_add hQ hR] at hm
  have hq : (∫ ω,Q ω ∂μ)≤(3/4:ℝ) := by
    unfold Q
    rw [integral_add (integrable_const _) (hS.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have h := div_le_div_of_nonneg_right h₂ (show 0≤4*C by positivity)
    rw [show C/(4*C)=1/4 by field_simp [hC.ne']] at h
    linarith only [h]
  have hr : (∫ ω,R ω ∂μ)=μ.real E*C := by
    unfold R
    rw [integral_indicator hEmeas,setIntegral_const,smul_eq_mul]
  rw [hr] at hm
  change 1/(4*C)≤μ.real E
  apply (div_le_iff₀ (by positivity : 0<4*C)).mpr
  linarith only [hm,hq]

/-- Bound the log expectation from a bounded normalized second
moment and log variance; no exponential concentration is needed. -/
theorem normalized_log_floor (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω→ℝ} (hM : Measurable Z)
    (hI : Integrable Z μ) (hS : Integrable (fun ω=>Z ω^2) μ)
    (hE : (∫ ω,Z ω ∂μ)=1) {C V : ℝ} (hC : 0<C) (hV : 0≤V)
    (h₂ : (∫ ω,Z ω^2 ∂μ)≤C)
    (hVar : Integrable (fun ω=>(Real.log (Z ω)-(∫ w,Real.log (Z w) ∂μ))^2) μ)
    (hVarCap : (∫ ω,(Real.log (Z ω)-(∫ w,Real.log (Z w) ∂μ))^2 ∂μ)≤V) :
    -Real.log 2-Real.sqrt (4*C*V) ≤ ∫ ω,Real.log (Z ω) ∂μ := by
  let L := ∫ ω,Real.log (Z ω) ∂μ
  let s := -Real.log 2-L
  let E := {ω | (1/2:ℝ)≤Z ω}
  change -Real.log 2-Real.sqrt (4*C*V)≤L
  by_contra! h
  have hr : Real.sqrt (4*C*V)<s := by unfold s; linarith
  have hs : 0<s := (Real.sqrt_nonneg _).trans_lt hr
  have hPrev : 1/(4*C)≤μ.real E := half_weight_prevalence μ hM hI hS hE hC h₂
  let Q (ω : Ω) := (Real.log (Z ω)-L)^2
  have hSub : E ⊆ {ω | s^2≤Q ω} := by
    intro ω hw
    have hL := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hw
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub] at hL
    have hD : s≤Real.log (Z ω)-L := by unfold s; linarith only [hL]
    exact (sq_le_sq₀ hs.le (hs.le.trans hD)).mpr hD
  have hBig : 1/(4*C)≤μ.real {ω | s^2≤Q ω} :=
    hPrev.trans (measureReal_mono hSub (measure_ne_top _ _))
  have hMk := (mul_meas_ge_le_integral_of_nonneg (f:=Q)
    (Eventually.of_forall fun _=>sq_nonneg _) hVar (s^2)).trans hVarCap
  have h := (mul_le_mul_of_nonneg_left hBig (sq_nonneg s)).trans hMk
  have hdiv : s^2/(4*C)≤V := by simpa only [div_eq_mul_inv,one_mul] using h
  have hsV : s^2≤4*C*V := by
    have hx := (div_le_iff₀ (show 0<4*C by positivity)).mp hdiv
    linarith only [hx]
  have hstrict := (sq_lt_sq₀ (Real.sqrt_nonneg _) hs.le).mpr hr
  rw [Real.sq_sqrt (by positivity : 0≤4*C*V)] at hstrict
  exact (not_lt.mpr hsV) hstrict

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.half_weight_prevalence
#print axioms SK.ProjectedOverlap.normalized_log_floor

