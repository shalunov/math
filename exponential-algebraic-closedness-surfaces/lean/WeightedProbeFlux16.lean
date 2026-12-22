module
public import WeightedAreaProbe16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def probeCost (p:Plane)(r:ℝ)(φ:ℂ→Plane)(z:ℂ):ℝ≥0∞:=
  ∫⁻l in ball (0:ℂ) 1, ENNReal.ofReal |testFlux (probe p r ∘ φ) (pencil p l ∘ φ) z|
theorem probeCost_zero {p:Plane}{r:ℝ}{φ:ℂ→Plane}{z:ℂ}(c:ContinuousAt φ z)
    {k:ℝ}(off:probe p r =ᶠ[𝓝 (φ z)] fun _=>k):probeCost p r φ z=0:=by
  have eq:fderiv ℝ (probe p r ∘ φ) z=0:=by
    have eq':(probe p r ∘ φ) =ᶠ[𝓝 z] fun _ : ℂ=>k:=off.comp_tendsto c
    rw [eq'.fderiv_eq];simp
  simp [probeCost,testFlux,eq]
/-- For every holomorphic curve, the averaged physical test costs at most a
fixed multiple of area in the *same* radius-r ball, times r⁻². -/
theorem average_probe_flux:
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀(p:Plane){r:ℝ},0<r→∀{φ:ℂ→Plane}{z:ℂ},DifferentiableAt ℂ φ z→
       ENNReal.ofReal (r^2)*probeCost p r φ z ≤
          K*(closedBall p r).indicator (fun _=>ENNReal.ofReal ((speed φ z)^2)) (φ z):=by
  obtain ⟨C,cp,bd⟩:=probe_derivative
  refine ⟨ENNReal.ofReal (4*C)*(2*kernelBudget),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) kernelBudget_lt.ne),?_⟩
  intro p r rp φ z an
  by_cases outside:r<‖φ z-p‖
  · rw [probeCost_zero an.continuousAt (probe_high rp outside),mul_zero];exact bot_le
  rw [indicator_of_mem (by simpa [mem_closedBall,dist_eq_norm] using le_of_not_gt outside)]
  by_cases inside:‖φ z-p‖<r/2
  · rw [probeCost_zero an.continuousAt (probe_low rp inside),mul_zero];exact bot_le
  have nr:0<‖φ z-p‖:=lt_of_lt_of_le (half_pos rp) (le_of_not_gt inside)
  have h:=average_flux p an ((probe_smooth p r).differentiable (by norm_num) (φ z)) (sub_ne_zero.mp (norm_pos_iff.mp nr))
  change ENNReal.ofReal ‖φ z-p‖*probeCost p r φ z≤_ at h
  have rd:2*r*‖fderiv ℝ (probe p r) (φ z)‖≤2*C:=by
    have d:=(le_div_iff₀ rp).mp (bd p (φ z) r rp)
    linarith
  calc
    _≤ENNReal.ofReal (2*r)*(ENNReal.ofReal ‖φ z-p‖*probeCost p r φ z):=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      gcongr
      nlinarith [mul_nonneg rp.le (show 0≤2*‖φ z-p‖-r by linarith [le_of_not_gt inside])]
    _≤_:=mul_le_mul_right h _
    _= ENNReal.ofReal ((2*r*‖fderiv ℝ (probe p r) (φ z)‖)*2*(speed φ z)^2)*(2*kernelBudget):=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)];congr 2 <;>ring
    _≤ENNReal.ofReal ((4*C)*(speed φ z)^2)*(2*kernelBudget):=by
      gcongr 2
      nlinarith [mul_nonneg (show 0≤2*C-2*r*‖fderiv ℝ (probe p r) (φ z)‖ by linarith) (sq_nonneg (speed φ z))]
    _=_:=by rw [ENNReal.ofReal_mul (by positivity)];ring
end EAC.ResultI.Weighted15.Divisor16
end
