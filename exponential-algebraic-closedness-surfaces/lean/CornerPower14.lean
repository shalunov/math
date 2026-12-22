module
public import MixedCorner14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14
variable {r : ℕ} {B : ℝ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

private theorem move_power {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v)
    {a b i j : ℕ} (h : i ≤ a) (h' : i+j ≤ a+b) :
    u^a * v^b ≤ u^i * v^j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk] at h' ⊢
  rw [pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu i)
  calc
    u^k * v^b ≤ v^k * v^b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv k) (pow_nonneg (hu.trans huv) b)
    _ = v^(k+b) := (pow_add ..).symm
    _ ≤ v^j := pow_le_pow_of_le_one (hu.trans huv) hv (by omega)

private theorem pow_inside {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) {d : ℕ} (hd : 0 < d) :
    u^d ∈ Ioo (0:ℝ) 1 := ⟨pow_pos hu.1 _, pow_lt_one₀ hu.1.le hu.2 hd.ne'⟩

/-- Trading excess powers toward the coordinate nearer the boundary removes
    the apparent loss in the other coordinate; the joint exponent budget is
    crucial (two separate one-dimensional estimates do not suffice). -/
theorem weighted_mixed (h : MixedProfile r B P) (i j d a b : ℕ)
    (hi : i+1 ≤ r) (hj : j+1 ≤ r) (hd : 0 < d)
    (ha : d*i ≤ a) (hb : d*j ≤ b) (hab : d*i + d*j + d ≤ a+b)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    |P (i+1) (j+1) (u^d) (v^d)| * u^a * v^b ≤
      max (growth i * growth (j+1) * B) (growth (i+1) * growth j * B) := by
  have hU := pow_inside hu hd
  have hV := pow_inside hv hd
  rcases le_total u v with huv|hvu
  · have H := from_x h i (j+1) hi hj hU hV
    rw [← pow_mul,← pow_mul] at H
    have e : d*i + d*(j+1) ≤ a+b := by rw [Nat.mul_succ];omega
    have W := move_power hu.1.le hv.2.le huv ha e
    rw [mul_assoc] at H ⊢
    exact ((mul_le_mul_of_nonneg_left W (abs_nonneg _)).trans H).trans (le_max_left ..)
  have H := from_y h (i+1) j hi hj hU hV
  rw [← pow_mul,← pow_mul] at H
  have e : d*j + d*(i+1) ≤ b+a := by rw [Nat.mul_succ];omega
  have W := move_power hv.1.le hu.2.le hvu hb e
  rw [mul_comm (v^b) (u^a), mul_comm (v^(d*j)) (u^(d*(i+1)))] at W
  rw [mul_assoc] at H ⊢
  exact ((mul_le_mul_of_nonneg_left W (abs_nonneg _)).trans H).trans (le_max_right ..)

/-- The mixed Faà di Bruno summands after (u,v) ↦ (uᵈ,vᵈ).
    For any rectangular requested order k,l ≤ R, d = 2R suffices.
    There is no independent saved derivative in each coordinate. -/
theorem power_mixed_term (h : MixedProfile r B P) (i j d k l : ℕ)
    (hi : i+1 ≤ r) (hj : j+1 ≤ r) (hd : 0 < d) (hdeg : k+l ≤ d)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    |P (i+1) (j+1) (u^d) (v^d)| * u^(d*(i+1)-k) * v^(d*(j+1)-l) ≤
      max (growth i * growth (j+1) * B) (growth (i+1) * growth j * B) := by
  apply weighted_mixed h _ _ _ _ _ hi hj hd _ _ _ hu hv <;> simp only [Nat.mul_succ] <;> omega

end EAC.ResultI.Count.HP.Geo.Corner14
end
