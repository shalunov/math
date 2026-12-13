module

public import Minkowski50.Step50
public import Minkowski50.Packing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open MeasureTheory Matrix Finset Real Metric Set Filter Topology
open scoped ENNReal
namespace Inhomogeneous
variable {n : ℕ}

lemma cap_integral1 (n : ℕ) (hn : 0 < n) (c R : ℝ) (hR : 0 ≤ R)
    (h : c = 2*R^2) :
    (n:ℝ)* (∫ y in Ioi (0 : ℝ), y^(n-1)*max (c-2*y^2) 0) =
       c * R ^ n / (n/2 + 1 : ℝ) := by
  have he : ∫ y in Ioi (0 : ℝ), y^(n-1)*max (c-2*y^2) 0 =
      ∫ y in (0 : ℝ)..R, (c * y^(n-1) - 2*y^(n+1)) := by
    rw [intervalIntegral.integral_of_le hR, ← Ioi_inter_Iic,← setIntegral_indicator measurableSet_Iic]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy' : 0 < y := hy
    by_cases hr : y ≤ R
    · rw [indicator_of_mem (Set.mem_Iic.mpr hr),max_eq_left (show 0 ≤ c-2*y^2 by nlinarith),show n+1 = (n-1)+2 by omega,
        pow_add]
      ring
    · rw [indicator_of_notMem (mt Set.mem_Iic.mp hr),max_eq_right (show c-2*y^2 ≤ 0 by nlinarith),mul_zero]
  have hb : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [he,intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,zero_pow (by omega),zero_pow (by omega),Nat.sub_add_cancel hn,
    Nat.cast_sub hn, Nat.cast_one, Nat.cast_add,Nat.cast_one, pow_succ, pow_succ,h,sub_add_cancel]
  field_simp
  ring

noncomputable def ballV (n : ℕ) : ℝ := (√π)^n / Gamma ((n:ℝ)/2+1)
lemma ballV_pos (n : ℕ) : 0 < ballV n :=
  div_pos (pow_pos (sqrt_pos_of_pos pi_pos) _) (Gamma_pos_of_pos (by positivity))

lemma volume_unit {n : ℕ} (hn : 0 < n) :
    volume.real (ball (0 : Euc n) 1) = ballV n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.ofReal_one,
    one_pow,one_mul]
  exact ENNReal.toReal_ofReal (ballV_pos n).le

lemma cap_integral (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x : Euc n, max (c - 2*‖x‖^2) 0) =
      c * ((√(c/2) * √π)^n / Gamma ((n:ℝ)/2+2)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := cap_integral1 n hn c (√(c/2)) (sqrt_nonneg _)
    (by rw [sq_sqrt (by positivity)]; ring)
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => max (c - 2*r^2) 0),
      finrank_euclideanSpace,Fintype.card_fin,volume_unit hn,nsmul_eq_mul]
  simp only [smul_eq_mul]
  rw [mul_left_comm (n:ℝ),h,show (n:ℝ)/2+2 = ((n:ℝ)/2+1)+1 by ring,
      Gamma_add_one (by positivity)]
  unfold ballV
  rw [mul_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Inhomogeneous
