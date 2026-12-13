module

public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

lemma wave_pos {X : ℝ} (h : (turn m:ℝ) < X) : 0 < wave m X := by
  have h0 := (Nat.cast_nonneg _).trans_lt h
  exact mul_pos (pow_pos h0 _) (sub_pos.mpr h)

lemma wave_scale {X x r : ℝ} (ht : tauW m < X) (hr : 1 ≤ r) (he : x^2 = X*r^2) :
    wave (m+1) X * r^(4*m+4) ≤ wave (m+1) (x^2) := by
  have h0 := (Nat.cast_nonneg _).trans_lt ht
  have hh : 1 ≤ r^2 := one_le_pow₀ hr
  have hh' : (X-tauW m)*r^2 ≤ X*r^2-tauW m := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (turn (m+1))) (sub_nonneg.mpr hh)]
  rw [he,wave,wave,show 2*(m+1)-1 = 2*m+1 by omega,mul_pow]
  calc
    _ = X^(2*m+1) * (r^2)^(2*m+1) * ((X-tauW m)*r^2) := by
      rw [← pow_mul,show 4*m+4 = 2*(2*m+1)+2 by omega,pow_add]
      unfold tauW; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh' (by positivity)

lemma wave_packet {X x r : ℝ} (hx : 0 < x) (ht : tauW m < X)
    (hr : 1 ≤ r) (he : x^2 = X*r^2) :
    √(wave (m+1) X) * (|fball m x| / r)^2 ≤
    (oddProd (m+1):ℝ)^2 * (r ^ energyPower (m+1))⁻¹ := by
  have hr' : 0 < r := by linarith
  have h0 := (Nat.cast_nonneg _).trans_lt ht
  have ht' : tauW m < x^2 := ht.trans_le (by rw [he]; exact le_mul_of_one_le_right h0.le (one_le_pow₀ hr))
  have h := (mul_le_mul_of_nonneg_right (wave_scale ht hr he)
    (by positivity : 0 ≤ fball m x^4)).trans (wave_estimate hx ht')
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),div_pow,sq_abs]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (wave_pos ht).le,
    show energyPower (m+1) = 2*m+4 by unfold energyPower; omega]
  rw [show 2*m+4 = 2*m+2+2 by omega,pow_add r (2*m+2) 2]
  field_simp
  convert! h using 1 <;> ring

end Inhomogeneous
end
