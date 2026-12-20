module

public import SKFockCubicColdKernel
public import SKFockOneRootPhysicalForce
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set SKFock Marked
open scoped BigOperators ENNReal Topology

variable {J : Type*} [Fintype J]

/-- Restriction to actual centered physical period only, retaining the
original oscillator covariances. Extension by zero discards no event
on the circle. -/
def cubicCenteredThermalKernel (Ω g : J→ℝ) (β t : ℝ) : ℝ :=
  (Ioo (-β/2) (β/2)).indicator (originalFoldedBath Ω g β) t

/-- Fixed finite positive bath and its own exponentially decaying
Lebesgue dominating function. The bound is not asserted uniformly in
the IR cutoff removal, which comes strictly later. -/
def cubicFixedBathDominant (Ω g : J→ℝ) (t : ℝ) : ℝ :=
  ∑ j,(g j)^2*(2/(1-Real.exp (-(Ω j))))*Transfer.free (Ω j) t

theorem original_folded_osc_nonneg {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (g : J→ℝ)
    {β : ℝ} (hβ : 0<β) (t : ℝ) : 0≤originalFoldedBath Ω g β t := by
  unfold originalFoldedBath
  exact Finset.sum_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (by
    unfold periodicOsc foldedOsc
    exact div_nonneg (by positivity) (foldedOsc_denom_pos (hΩ j) hβ).le))

theorem original_folded_osc_period {Ω : J→ℝ} (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    Function.Periodic (originalFoldedBath Ω g β) β := by
  intro t
  unfold originalFoldedBath
  exact Finset.sum_congr rfl (fun j _=>congrArg ((g j)^2*·) (periodicOsc_period (Ω j) β hβ t))

theorem original_folded_bare_mass {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    {β : ℝ} (hβ : 0<β) :
    (∫ t in Icc 0 β,originalFoldedBath Ω g β t)=∑ j,2*(g j)^2/Ω j := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hβ.le]
  unfold originalFoldedBath
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,periodicOsc_integral (hΩ j) hβ]
    ring
  · intro j _
    have hC := original_foldedBath_continuous (J:=Unit) (Ω:=fun _=>Ω j)
      (fun _=>hΩ j) (fun _=>1) hβ
    have hEq : originalFoldedBath (fun _ : Unit=>Ω j) (fun _=>1) β=periodicOsc (Ω j) β := by
      funext t
      simp [originalFoldedBath]
    rw [hEq] at hC
    exact (hC.const_mul _).intervalIntegrable 0 β

theorem original_source_linear_force_cap {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    {β : ℝ} (hβ : 0<β) (y : PathP) :
    |originalSourceLinearForce β (originalFoldedBath Ω g β) y|≤∑ j,2*(g j)^2/Ω j := by
  rw [←original_folded_bare_mass hΩ g hβ]
  unfold originalSourceLinearForce
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    change ‖originalFoldedBath Ω g β t*signP y t‖=originalFoldedBath Ω g β t
    rw [Real.norm_eq_abs,abs_mul,signUnitP,mul_one,abs_of_nonneg (original_folded_osc_nonneg hΩ g hβ t)])

theorem cubicFixedBathDominant_integrable {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    Integrable (cubicFixedBathDominant Ω g) := by
  unfold cubicFixedBathDominant
  exact integrable_finsetSum _ (fun j _=>((Transfer.free_integral _ (hΩ j)).1).const_mul _)

theorem cubicCenteredThermalKernel_domination {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (g : J→ℝ) {β : ℝ} (hβ : 1≤β) (t : ℝ) :
    |cubicCenteredThermalKernel Ω g β t|≤cubicFixedBathDominant Ω g t := by
  by_cases ht : t∈Ioo (-β/2) (β/2)
  · rw [cubicCenteredThermalKernel,indicator_of_mem ht,
      abs_of_nonneg (original_folded_osc_nonneg hΩ g (by linarith) t)]
    unfold originalFoldedBath cubicFixedBathDominant
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc,Transfer.free]
    exact mul_le_mul_of_nonneg_left (periodicOsc_centered_cubic_domination (hΩ j) hβ t
      (abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩)) (sq_nonneg _)
  · rw [cubicCenteredThermalKernel,indicator_of_notMem ht,abs_zero]
    unfold cubicFixedBathDominant Transfer.free
    exact Finset.sum_nonneg (fun j _=>mul_nonneg
      (mul_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (by
        have h := foldedOsc_denom_pos (hΩ j) (by norm_num : (0:ℝ)<1)
        simpa only [mul_one] using h.le))) (Real.exp_nonneg _))

theorem originalFoldedBath_tendsto_originalBare {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (t : ℝ) :
    Tendsto (fun β : ℝ=>originalFoldedBath Ω g β t) atTop (𝓝 (originalBareTime Ω g t)) := by
  unfold originalFoldedBath originalBareTime
  exact tendsto_finsetSum _ (fun j _=>(periodicOsc_tendsto_line (hΩ j) t).const_mul _)

theorem cubicCenteredThermalKernel_tendsto_originalBare {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (t : ℝ) :
    Tendsto (fun β : ℝ=>cubicCenteredThermalKernel Ω g β t) atTop (𝓝 (originalBareTime Ω g t)) := by
  apply (originalFoldedBath_tendsto_originalBare hΩ g t).congr'
  filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
  rw [cubicCenteredThermalKernel,indicator_of_mem]
  exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_source_linear_force_cap
#print axioms SK.PhysicalRenewal.Mehl.cubicCenteredThermalKernel_tendsto_originalBare
