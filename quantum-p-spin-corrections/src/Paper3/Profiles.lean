module

public import Paper3.Squeeze
public import Mathlib.Analysis.Convex.Deriv
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
abbrev Time := ℝ × ℝ
abbrev clock (L : ℝ) := volume.restrict (Set.Icc (0:ℝ) L)
abbrev area (L : ℝ) := (clock L).prod (clock L)

def pm (b : Bool) : ℝ := if b then 1 else -1
def pair (w : Loop) (z : Time) := pm (value w z.1)*pm (value w z.2)
def q (w : Paths n) (z : Time) := total (fun x => pair x z) w / n
theorem pair_meas : Measurable (fun z : Loop × Time => pair z.1 z.2) := by
  have hp := measurable_of_countable pm
  exact (hp.comp (measurable_value.comp (f := fun z : Loop × ℝ × ℝ => (z.1, z.2.1))
    (measurable_fst.prodMk measurable_snd.fst))).mul
    (hp.comp (measurable_value.comp (f := fun z : Loop × ℝ × ℝ => (z.1, z.2.2))
      (measurable_fst.prodMk measurable_snd.snd)))
theorem pair_abs (w : Loop) (z : Time) : |pair w z| = 1 := by
  have h (b : Bool) : |pm b| = 1 := by cases b <;> norm_num [pm]
  rw [pair,abs_mul,h,h,one_mul]
theorem pair_B (w : Loop) : B (pair w) :=
  B.of_bound (pair_meas.comp (f := fun z : Time => (w, z)) (measurable_const.prodMk measurable_id)) (fun z => (pair_abs w z).le)

theorem q_meas (w : Paths n) : Measurable (q w) :=
  (Finset.measurable_sum univ (fun i _ => (pair_B (w i)).meas)).div_const _
theorem q_bd (w : Paths n) (z : Time) : |q w z| ≤ 1 := by
  unfold q total
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [pair_abs])

theorem q_power (w : Paths n) (p : ℕ) : B (fun z => q w z ^ p) := by
  refine B.of_bound ((q_meas w).pow_const p) (c:=1) fun z => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (q_bd w z)

theorem cov_integral (w : Paths n) (p : ℕ) (L : ℝ) :
    actionCov p L w w / 2 = (n:ℝ)/4 * ∫ z, q w z ^ p ∂area L := by
  have he : (∫ z, q w z ^ p ∂area L) =
      ∑ x, occupation L w x * ∑ y, occupation L w y * overlap x y ^ p := by
    rw [integral_prod _ ((q_power w p).int _)]
    rw [visit_sum L w (fun x => ∑ y, occupation L w y * overlap x y ^ p)]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp only
    rw [visit_sum L w (fun y => overlap (state w t) y ^ p)]
    rfl
  rw [he,cov_overlap]
  simp only [mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

def line (p : ℕ) (y x : ℝ) := y^p + p*y^(p-1)*(x-y)
theorem support (he : Even p) (y x : ℝ) : line p y x ≤ x^p := by
  have hc := he.convexOn_pow (𝕜:=ℝ)
  unfold line
  rcases lt_trichotomy y x with h|h|h
  · have hh := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (hasDerivAt_pow p y)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp [h]
  · have hh := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (hasDerivAt_pow p y)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem line_error (p : ℕ) {y x : ℝ} (hy : |y| ≤ 1) (hx : |x| ≤ 1) :
    x^p - line p y x ≤ 2*p*|x-y| := by
  have hh := (abs_pow_sub_pow_le x y p).trans
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy)))
  have hd : |(p:ℝ)*y^(p-1)*(x-y)| ≤ p*|x-y| := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) hy)) (abs_nonneg _)
  unfold line
  linarith [(abs_le.mp hh).2,(abs_le.mp hd).1]
end Paper3.Thermo
