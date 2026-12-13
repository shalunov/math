module

public import Minkowski50.MomentBridge
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

lemma latit_le (x : ℝ) : latit x ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith⟩
lemma unit_dot {v : Euc n} (hv : ‖v‖ = 1) (y : Sph n) :
    ⟪v,(y:Euc n)⟫ ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm v (y:Euc n)
  rw [normS,hv,one_mul] at h
  exact abs_le.mp h

theorem sphere_slice {v : Euc (n+3)} (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y : Sph (n+3), f ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1, f x * latit x^n := by
  let X := fun g : ℝ → ℝ => ∫ y : Sph (n+3), g ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)
  let Y := fun g : ℝ → ℝ => ∫ x in (-1:ℝ)..1, g x * latit x^n
  change X f = band n * Y f
  by_contra hne
  let a := (area (n+3)).real univ
  have ha : 0 ≤ a := measureReal_nonneg
  have hb := band_pos n
  let ε := |X f - band n*Y f| / (1+a+2*band n)
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hp
  let g := fun t => p.eval t
  have hg : Continuous g := p.continuous
  have hc := latit_cont
  have hx : |X g - X f| ≤ ε*a := by
    unfold X
    rw [← integral_sub (area_integrable (by fun_prop)) (area_integrable (by fun_prop)),
        ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]; exact (hp' _ (unit_dot hv y)).le)
  have hy : |Y g - Y f| ≤ 2*ε := by
    unfold Y
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← Real.norm_eq_abs]
    have h2 : 2*ε = ε * |(1:ℝ)-(-1)| := by norm_num; ring
    rw [h2]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    rw [← sub_mul, Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (latit_nn _) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (latit_nn _) (latit_le x))).trans
      (hp' x (Ioc_subset_Icc_self hx)).le
  have he : X g = band n * Y g := sphere_poly hv p
  have hctrl : |X f - band n*Y f| ≤ ε*a + band n*(2*ε) := by
    rw [show X f - band n*Y f = -(X g-X f)+band n*(Y g - Y f) by rw [he]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_of_pos hb]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy hb.le)
  have heps : ε * (1+a+2*band n) = |X f - band n*Y f| := div_mul_cancel₀ _ (by positivity)
  linarith

lemma gamma_half_step (x : ℝ) (hx : 0 < x) :
    x * Gamma (x + 1/2)^2 ≤ Gamma (x+1)^2 := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hx (show 0 < x+1 by positivity) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [show (1:ℝ)/2*x + 1/2*(x+1) = x+1/2 by ring,← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at h
  have hg := Gamma_pos_of_pos hx
  have hg' : 0 < Gamma (x+1) := Gamma_pos_of_pos (by positivity)
  have h2 := (sq_le_sq₀ (Gamma_pos_of_pos (by positivity)).le (by positivity)).mpr h
  rw [mul_pow,sq_sqrt hg.le,sq_sqrt hg'.le] at h2
  calc
    _ ≤ x*(Gamma x*Gamma (x+1)) := mul_le_mul_of_nonneg_left h2 hx.le
    _ = _ := by rw [← mul_assoc,← Gamma_add_one hx.ne',pow_two]

lemma area_bound (n : ℕ) :
    ((n:ℝ)+1)*ballV (n+1) ≤ √(2*π*((n:ℝ)+1))*ballV n := by
  let d := (n:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  unfold ballV
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  change d*(√π^n*√π/Gamma (d/2+1)) ≤ √(2*π*d)*(√π^n/Gamma ((n:ℝ)/2+1))
  rw [show (n:ℝ)/2+1 = d/2+1/2 by unfold d; ring]
  have g : 0 < Gamma (d/2+1) := Gamma_pos_of_pos (by positivity)
  have g' : 0 < Gamma (d/2+1/2) := Gamma_pos_of_pos (by positivity)
  have h := gamma_half_step (d/2) (by positivity)
  have h2 : d*√π*Gamma (d/2+1/2) ≤ √(2*π*d)*Gamma (d/2+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt pi_pos.le,mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*π*d by positivity)]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ g g']
  nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (√π)^n by positivity)]

end Inhomogeneous
end
