module

public import SKFockEndpointGaussianMGF
public import SKFockCubicGaussianMoment

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open MeasureTheory Finset Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
variable {m : ℕ}

def cubicEndpointDensity (Ω : ℝ) (d f : Fin (m+1)→ℝ)
    (x : Fin (m+1)→ℝ) : ℝ≥0 := Real.toNNReal (cubicDrivenEndpointWeight Ω d f x)

def cubicEndpointLaw (Ω : ℝ) (d f : Fin (m+1)→ℝ) : Measure (Fin (m+1)→ℝ) :=
  (ENNReal.ofReal (∫ x, cubicDrivenEndpointWeight Ω d f x))⁻¹ •
    volume.withDensity (fun x => (cubicEndpointDensity Ω d f x : ℝ≥0∞))

theorem cubic_driven_weight_pos {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (x : Fin (m+1)→ℝ) :
    0<cubicDrivenEndpointWeight Ω d f x := by
  unfold cubicDrivenEndpointWeight
  exact Finset.prod_pos (fun j _ => by
    unfold drivenKernel
    exact mul_pos (Real.exp_pos _) (kernel_pos hΩ (hd j) _ _))

theorem cubic_driven_partition_pos {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) :
    0<(∫ x,cubicDrivenEndpointWeight Ω d f x) := by
  have hf := scalar_unforced_calendar_ring hΩ (extendPositiveClock d hd) m
  simp_rw [extendPositiveClock_apply,extendPositiveClock_clockSum] at hf
  have ht := actual_calendar_continuous_force_tilt hΩ d f hd (fun _ => 1)
  simp only [one_mul] at ht
  change (∫ x,cubicDrivenEndpointWeight Ω d f x) = _ * ∫ x,cubicFreeEndpointWeight Ω d x at ht
  rw [ht]
  apply mul_pos (Real.exp_pos _)
  change 0 < ∫ x : Fin (m+1)→ℝ,∏ j,kernel Ω (d j) (x j) (x (finRotate (m+1) j))
  rw [hf]
  apply inv_pos.mpr
  apply mul_pos (by norm_num)
  apply Real.sinh_pos_iff.mpr
  exact div_pos (mul_pos hΩ (Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty)) (by norm_num)

theorem cubic_endpoint_density_measurable (Ω : ℝ) (d f : Fin (m+1)→ℝ) :
    Measurable (cubicEndpointDensity Ω d f) := by
  unfold cubicEndpointDensity cubicDrivenEndpointWeight drivenKernel kernel exponent
  fun_prop

theorem cubic_endpoint_law_probability {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) : IsProbabilityMeasure (cubicEndpointLaw Ω d f) := by
  have hp := cubic_driven_partition_pos hΩ d f hd
  have hi : Integrable (cubicDrivenEndpointWeight Ω d f) := by
    by_contra h
    exact hp.ne' (integral_undef h)
  have hnn : 0 ≤ᵐ[volume] cubicDrivenEndpointWeight Ω d f :=
    ae_of_all _ (fun x=> (cubic_driven_weight_pos hΩ d f hd x).le)
  refine ⟨?_⟩
  rw [cubicEndpointLaw,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  change (ENNReal.ofReal (∫ x,cubicDrivenEndpointWeight Ω d f x))⁻¹*
    (∫⁻ x,ENNReal.ofReal (cubicDrivenEndpointWeight Ω d f x))=1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ENNReal.inv_mul_cancel (by exact ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]

theorem actual_root_green_pos {Ω : ℝ} (hΩ : 0<Ω) (d : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) : 0<loopGreen Ω (∑ j,d j) 0 := by
  have hd' : 0<∑ j,d j := Finset.sum_pos (fun j _=>hd j) Finset.univ_nonempty
  have hs : 0<Real.sinh (Ω*(∑ j,d j)/2) :=
    Real.sinh_pos_iff.mpr (div_pos (mul_pos hΩ hd') (by norm_num))
  unfold loopGreen
  exact div_pos (Real.cosh_pos _) (mul_pos (mul_pos (by norm_num) hΩ) hs)

theorem cubic_endpoint_law_integral {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (G : (Fin (m+1)→ℝ)→ℝ) :
    (∫ x,G x ∂cubicEndpointLaw Ω d f)=
      (∫ x,cubicDrivenEndpointWeight Ω d f x)⁻¹*
        (∫ x,G x*cubicDrivenEndpointWeight Ω d f x) := by
  rw [cubicEndpointLaw,integral_smul_measure,
    integral_withDensity_eq_integral_smul (cubic_endpoint_density_measurable Ω d f)]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal (cubic_driven_partition_pos hΩ d f hd).le,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change (cubicEndpointDensity Ω d f x : ℝ)*G x=G x*cubicDrivenEndpointWeight Ω d f x
    rw [cubicEndpointDensity,Real.coe_toNNReal _ (cubic_driven_weight_pos hΩ d f hd x).le,mul_comm])

/-- The literal normalized one-mode endpoint law. Its conditional
mean is the genuine calendar force shift; its variance is the genuine
periodic diagonal Green function. -/
theorem actual_driven_endpoint_is_gaussian {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (r : Fin (m+1)) :
    (cubicEndpointLaw Ω d f).map (fun x=>x r) =
      gaussianReal (actualCalendarForceShift Ω d f r)
        (Real.toNNReal (loopGreen Ω (∑ j,d j) 0)) := by
  let a := actualCalendarForceShift Ω d f r
  let v := Real.toNNReal (loopGreen Ω (∑ j,d j) 0)
  let ν := cubicEndpointLaw Ω d f
  let _ : IsProbabilityMeasure ν := cubic_endpoint_law_probability hΩ d f hd
  have hMGF : mgf (fun x=>x r) ν = mgf (fun x=>x) (gaussianReal a v) := by
    funext s
    rw [mgf_fun_id_gaussianReal]
    change (∫ x,Real.exp (s*x r) ∂ν)=_
    rw [cubic_endpoint_law_integral hΩ d f hd,original_driven_root_mgf hΩ d f hd]
    rw [show (v : ℝ)=loopGreen Ω (∑ j,d j) 0 from
      Real.coe_toNNReal _ (actual_root_green_pos hΩ d hd).le]
    let Z := ∫ x,cubicDrivenEndpointWeight Ω d f x
    let W := Real.exp (s*actualCalendarForceShift Ω d f r+
       s^2*loopGreen Ω (∑ j,d j) 0/2)
    change Z⁻¹*(W*Z)=_
    rw [show Z⁻¹*(W*Z)=W*(Z⁻¹*Z) by ring,
      inv_mul_cancel₀ (cubic_driven_partition_pos hΩ d f hd).ne',mul_one]
    unfold W a
    congr 1
    ring
  have hE := integrableExpSet_eq_of_mgf hMGF
  rw [integrableExpSet_fun_id_gaussianReal] at hE
  have hComplex : complexMGF (fun x=>x r) ν=complexMGF (fun x=>x) (gaussianReal a v) := by
    funext z
    apply eqOn_complexMGF_of_mgf hMGF
    simp [hE]
  have hMap := Measure.ext_of_complexMGF_eq
    (show AEMeasurable (fun x : Fin (m+1)→ℝ=>x r) ν from (measurable_pi_apply r).aemeasurable)
    (show AEMeasurable (fun x : ℝ=>x) (gaussianReal a v) from by fun_prop) hComplex
  simpa only [Measure.map_id'] using hMap

/-- The exact cubic field on one actual normalized physical calendar,
including all own-endpoint contractions. -/
theorem actual_driven_endpoint_cubic {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (r : Fin (m+1)) :
    (∫ x,(x r)^3 ∂cubicEndpointLaw Ω d f)=
      (actualCalendarForceShift Ω d f r)^3+
        3*loopGreen Ω (∑ j,d j) 0*actualCalendarForceShift Ω d f r := by
  rw [← integral_map (show AEMeasurable (fun x : Fin (m+1)→ℝ=>x r)
      (cubicEndpointLaw Ω d f) from (measurable_pi_apply r).aemeasurable)
    (show AEStronglyMeasurable (fun x : ℝ=>x^3) ((cubicEndpointLaw Ω d f).map
      (fun x=>x r)) from by fun_prop),
    actual_driven_endpoint_is_gaussian hΩ d f hd,SKFock.gaussian_cubic_moment,
    Real.coe_toNNReal _ (actual_root_green_pos hΩ d hd).le]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.actual_driven_endpoint_is_gaussian
#print axioms SK.PhysicalRenewal.Mehl.actual_driven_endpoint_cubic
