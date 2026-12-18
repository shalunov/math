module

public import ColdFeature
public import Paper3.Profiles

@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace Paper3.FrozenUpper

def meanFeature {n : ℕ} (p : ℕ) (L : ℝ) (w : Paths n) : EuclideanSpace ℝ (Word n p) :=
  L⁻¹ • ∑ x : Spin n, occupation L w x • physical_feature p x

theorem mean_feature_sq {n : ℕ} (hn : 0 < n) (p : ℕ) {L : ℝ} (hL : 0 < L) (w : Paths n) :
    ‖meanFeature p L w‖^2 = (∫ z, (Thermo.q w z)^p ∂Thermo.area L) / L^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : ‖∑ x : Spin n, occupation L w x • physical_feature p x‖^2 =
      ∑ x : Spin n, ∑ y : Spin n, occupation L w x * occupation L w y * overlap x y ^ p := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, feature_gram hn p, mul_assoc]
  have hcov := Thermo.cov_integral w p L
  rw [cov_overlap] at hcov
  have he : ‖∑ x : Spin n, occupation L w x • physical_feature p x‖^2 =
      ∫ z, (Thermo.q w z)^p ∂Thermo.area L := by
    rw [hsum]
    nlinarith only [hcov,hn']
  unfold meanFeature
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, he, inv_pow]
  ring

theorem physical_feature_defect {n : ℕ} (hn : 0 < n) (p : ℕ) {L : ℝ} (hL : 0 < L) (w : Paths n) :
    L^2 * (1-‖meanFeature p L w‖^2) = L^2 - ∫ z, (Thermo.q w z)^p ∂Thermo.area L := by
  rw [mean_feature_sq hn p hL]
  field_simp [hL.ne']

theorem cap_actionCov {n : ℕ} (hn : 0 < n) (p : ℕ) {L s : ℝ}
    (hL : 0 < L) (_hs : 0 ≤ s) (w : Paths n) (hcap : ‖meanFeature p L w‖ ≤ s) :
    actionCov p L w w ≤ (n:ℝ)/2 * L^2 * s^2 := by
  have h := Thermo.cov_integral w p L
  have hp := mean_feature_sq hn p hL w
  have hnorm : ‖meanFeature p L w‖^2 ≤ s^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcap _
  have he := (eq_div_iff (pow_ne_zero 2 hL.ne')).mp hp
  rw [← he] at h
  have hw := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (n:ℝ)/2 * L^2 by positivity)
  nlinarith

theorem cap_original_mgf {n : ℕ} (hn : 0 < n) (p : ℕ) {L s : ℝ}
    (hL : 0 < L) (hs : 0 ≤ s) (w : Paths n) (hcap : ‖meanFeature p L w‖ ≤ s) (t : ℝ) :
    (∫ g, Real.exp (t*action L g w) ∂disorder n p) ≤
      Real.exp ((n:ℝ)/4 * (t*L*s)^2) := by
  have h := replica_mgf p L t 0 w w
  simp only [zero_mul, add_zero, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  rw [h,Real.exp_le_exp]
  have h := cap_actionCov hn p hL hs w hcap
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  nlinarith

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.physical_feature_defect
#print axioms Paper3.FrozenUpper.cap_original_mgf
