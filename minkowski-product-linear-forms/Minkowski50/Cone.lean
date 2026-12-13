module

public import Minkowski50.CapArea
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}
open Cert

def alpha (r t : ℝ) := (r^2+t^2-1/2)/(2*r*t)
def frac (d : ℕ) : ℝ := ((d-1:ℕ):ℝ)/((d:ℝ)+3)
def tariff (d : ℕ) (S : ℝ) :=
  ((d:ℝ)+1)*√(2*π*d)*(1-frac d*S)

lemma frac_nn (d : ℕ) : 0 ≤ frac d := by unfold frac; positivity
lemma frac_lt (d : ℕ) : frac d < 1 := by
  have h : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  unfold frac
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma alpha_pos {r t : ℝ} (hr : 1 ≤ r) (ht : 0 < t) : 0 < alpha r t :=
  div_pos (by nlinarith) (by have : 0 < r := (by linarith); positivity)
lemma coast_eq (r t : ℝ) : coast r t = 1 - (alpha r t)^2 := rfl
lemma coast_le {r t : ℝ} (hr : 1 ≤ r) (ht : 0 < t) : coast r t ≤ 1/2 := by
  have hr' : 0 < r := by linarith
  unfold coast
  rw [div_pow]
  have hr2 : 0 ≤ r^2-1 := by nlinarith
  suffices 1/2 ≤ (r^2+t^2-1/2)^2/(2*r*t)^2 by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (r^2-1/2-t^2),mul_nonneg hr2 (sq_nonneg t)]

lemma tariff_pos {d : ℕ} (hd : 0 < d) {S : ℝ} (h : S ≤ 1) : 0 < tariff d S :=
  mul_pos (by positivity) (sub_pos.mpr ((mul_le_of_le_one_right (frac_nn d) h).trans_lt (frac_lt d)))

lemma sphere_estimate {d : ℕ} (hd : 3 ≤ d) {v : Euc d} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (area d).real univ * √(1-a^2)^(d+1) ≤ tariff d (1-a^2) *
      (∫ y : Sph d, max (⟪v,(y:Euc d)⟫-a) 0 ∂area d) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [area_total (by omega),sphere_slice (f:=fun t => max (t-a) 0) hv (by fun_prop)]
  have h1 := area_bound (n+2)
  rw [show ((n+2:ℕ):ℝ)+1 = ((n+3:ℕ):ℝ) by push_cast; ring] at h1
  have h2 := cap_base n ha ha'
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √(2*π*((n+3:ℕ):ℝ))*ballV (n+2)
    from mul_nonneg (sqrt_nonneg _) (ballV_pos _).le)
  have h4 := (mul_le_mul_of_nonneg_right h1
    (pow_nonneg (latit_nn a) (n+4))).trans h3
  have hβ : frac (n+3) = betaR n := by
    unfold frac betaR
    rw [show n+3-1 = n+2 by omega]
    push_cast
    ring
  unfold tariff band
  rw [hβ]
  rw [latit_sq (show a ∈ Icc (-1:ℝ) 1 from ⟨by linarith,ha'.le⟩)] at h4
  convert! h4 using 1
  push_cast
  ring


lemma tariff_sq (d : ℕ) (r t : ℝ) :
    tariff d (coast r t)^2 = price d r t π := by
  unfold tariff price frac
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  ring

lemma supply_sq {r t : ℝ} (hs : 0 < coast r t) (d s : ℕ) (w : ℝ) :
    (w*r^s*(4*r*t)*√(coast r t)^(d+1))^2 = value d s r t w := by
  unfold value
  rw [mul_pow,← pow_mul,Nat.mul_comm (d+1),pow_mul, sq_sqrt hs.le, pow_add r (2*s) 2,
    pow_mul r 2 s]
  ring

lemma edge_iff {d s : ℕ} {r t w : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (ht : 0 < t)
    (hw : 0 ≤ w) (hs : 0 < coast r t) :
    Edge d s r t w ↔ tariff d (coast r t) ≤ w*r^s*(4*r*t)*√(coast r t)^(d+1) := by
  have hr' : 0 < r := by linarith
  have hp := tariff_pos hd ((coast_le hr ht).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  rw [Edge, and_iff_right hs,← tariff_sq,← supply_sq hs,sq_le_sq₀ hp.le (by positivity)]

end Inhomogeneous
end
