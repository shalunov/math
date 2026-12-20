module

public import SKFockNormalizedEndpointGaussian
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open MeasureTheory Finset Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

variable {m : ℕ} {J : Type*} [Fintype J]

def physicalCalendarRootForce (c : J→ℝ) (r : Fin (m+1))
    (x : J→Fin (m+1)→ℝ) : ℝ := ∑ j,c j*x j r

def physicalCalendarCollectiveMean (Ω : J→ℝ) (d : Fin (m+1)→ℝ)
    (f : J→Fin (m+1)→ℝ) (c : J→ℝ) (r : Fin (m+1)) : ℝ :=
  ∑ j,c j*actualCalendarForceShift (Ω j) d (f j) r

def physicalCalendarCollectiveVariance (Ω : J→ℝ) (d : Fin (m+1)→ℝ)
    (c : J→ℝ) : ℝ :=
  ∑ j,(c j)^2*loopGreen (Ω j) (∑ i,d i) 0

theorem physical_calendar_collective_variance_nonneg
    {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (d : Fin (m+1)→ℝ) (hd : ∀ j,0<d j)
    (c : J→ℝ) : 0≤physicalCalendarCollectiveVariance Ω d c :=
  Finset.sum_nonneg (fun j _ =>mul_nonneg (sq_nonneg _) (actual_root_green_pos (hΩ j) d hd).le)

/-- Exact all-mode force law conditioned on one literal original calendar.
The independent components are the normalized physical driven Mehler
endpoint laws, not a different reference Gaussian. -/
theorem physical_calendar_collective_gaussian
    {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i)
    (f : J→Fin (m+1)→ℝ) (c : J→ℝ) (r : Fin (m+1)) :
    (Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j))).map (physicalCalendarRootForce c r) =
      gaussianReal (physicalCalendarCollectiveMean Ω d f c r)
        (Real.toNNReal (physicalCalendarCollectiveVariance Ω d c)) := by
  classical
  let ν (j : J) := cubicEndpointLaw (Ω j) d (f j)
  let _ (j : J) : IsProbabilityMeasure (ν j) := cubic_endpoint_law_probability (hΩ j) d (f j) hd
  let A := physicalCalendarCollectiveMean Ω d f c r
  let V := physicalCalendarCollectiveVariance Ω d c
  let v := Real.toNNReal V
  have hv : (v : ℝ)=V := Real.coe_toNNReal _ (physical_calendar_collective_variance_nonneg hΩ d hd c)
  have hM : Measurable (physicalCalendarRootForce c r) := by
    unfold physicalCalendarRootForce
    apply Finset.measurable_sum _
    intro j _
    have hJ : Measurable (fun x : J→Fin (m+1)→ℝ=>x j) := measurable_pi_apply j
    have hR : Measurable (fun x : Fin (m+1)→ℝ=>x r) := measurable_pi_apply r
    change Measurable (fun x : J→Fin (m+1)→ℝ =>
      c j*((fun y : Fin (m+1)→ℝ=>y r) ∘ (fun y : J→Fin (m+1)→ℝ=>y j)) x)
    exact (hR.comp hJ).const_mul (c j)
  have hMGF : mgf (physicalCalendarRootForce c r) (Measure.pi ν) =
      mgf (fun x=>x) (gaussianReal A v) := by
    funext s
    rw [mgf_fun_id_gaussianReal]
    change (∫ x,Real.exp (s*(∑ j,c j*x j r)) ∂Measure.pi ν)=_
    simp_rw [Finset.mul_sum,←mul_assoc,Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun j (x : Fin (m+1)→ℝ)=>Real.exp (s*c j*x r))
      (μ:=ν)]
    have hOne (j : J) : (∫ x,Real.exp (s*c j*x r) ∂ν j) =
        Real.exp (s*c j*actualCalendarForceShift (Ω j) d (f j) r+
          (s*c j)^2*loopGreen (Ω j) (∑ i,d i) 0/2) := by
      rw [cubic_endpoint_law_integral (hΩ j) d (f j) hd,original_driven_root_mgf (hΩ j) d (f j) hd]
      let Z := ∫ x,cubicDrivenEndpointWeight (Ω j) d (f j) x
      have hZ : Z≠0 := (cubic_driven_partition_pos (hΩ j) d (f j) hd).ne'
      change Z⁻¹*(_*Z)=_
      rw [show ∀ W : ℝ,Z⁻¹*(W*Z)=W*(Z⁻¹*Z) by intro W; ring,
        inv_mul_cancel₀ hZ,mul_one]
    simp_rw [hOne,←Real.exp_sum]
    rw [hv]
    congr 1
    unfold A V physicalCalendarCollectiveMean physicalCalendarCollectiveVariance
    rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul,Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl (fun j _=>by ring)
    · exact Finset.sum_congr rfl (fun j _=>by ring)
  have hE := integrableExpSet_eq_of_mgf hMGF
  rw [integrableExpSet_fun_id_gaussianReal] at hE
  have hC : complexMGF (physicalCalendarRootForce c r) (Measure.pi ν) =
      complexMGF (fun x=>x) (gaussianReal A v) := by
    funext z
    exact eqOn_complexMGF_of_mgf hMGF (by simp [hE])
  have hMap := Measure.ext_of_complexMGF_eq hM.aemeasurable
    (show AEMeasurable (fun x : ℝ=>x) (gaussianReal A v) from by fun_prop) hC
  simpa only [Measure.map_id'] using hMap

/-- Exact finite-mode conditional cubic before the remaining unbounded
operator trace identification. -/
theorem physical_calendar_collective_cubic
    {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i)
    (f : J→Fin (m+1)→ℝ) (c : J→ℝ) (r : Fin (m+1)) :
    (∫ x,(physicalCalendarRootForce c r x)^3
      ∂Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j))) =
      (physicalCalendarCollectiveMean Ω d f c r)^3+
        3*physicalCalendarCollectiveVariance Ω d c*physicalCalendarCollectiveMean Ω d f c r := by
  let ν := Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j))
  have hM : Measurable (physicalCalendarRootForce c r) := by
    unfold physicalCalendarRootForce
    apply Finset.measurable_sum _
    intro j _
    have hJ : Measurable (fun x : J→Fin (m+1)→ℝ=>x j) := measurable_pi_apply j
    have hR : Measurable (fun x : Fin (m+1)→ℝ=>x r) := measurable_pi_apply r
    change Measurable (fun x : J→Fin (m+1)→ℝ =>
      c j*((fun y : Fin (m+1)→ℝ=>y r) ∘ (fun y : J→Fin (m+1)→ℝ=>y j)) x)
    exact (hR.comp hJ).const_mul (c j)
  rw [← integral_map (μ:=ν) hM.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ=>x^3) (ν.map (physicalCalendarRootForce c r))
      from by fun_prop),physical_calendar_collective_gaussian hΩ d hd,SKFock.gaussian_cubic_moment,
      Real.coe_toNNReal _ (physical_calendar_collective_variance_nonneg hΩ d hd c)]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.physical_calendar_collective_gaussian
#print axioms SK.PhysicalRenewal.Mehl.physical_calendar_collective_cubic
