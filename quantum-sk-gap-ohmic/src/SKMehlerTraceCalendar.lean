module

public import SKMehlerScalar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


noncomputable section
open MeasureTheory Finset
open scoped Nat

namespace SK.PhysicalRenewal.Mehl

/-- Exact nested integration over the ordered flip times in a β interval. -/
def orderedVolume : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, β => ∫ t in 0..β, orderedVolume n t

theorem orderedVolume_factorial (n : ℕ) (β : ℝ) :
    orderedVolume n β = β^n/(n.factorial : ℝ) := by
  induction n generalizing β with
  | zero => simp [orderedVolume]
  | succ n hn =>
      simp_rw [orderedVolume, hn]
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [show (n.factorial : ℝ) ≠ 0 by positivity, show (n:ℝ)+1 ≠ 0 by positivity]

/-- Exact bare physical oscillator trace with its constant linear force. -/
theorem driven_diag_trace {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f : ℝ) :
    (∫ x, drivenKernel Ω t f x x) =
      Real.exp (t*f^2/(2*Ω^2)) * (2*Real.sinh (Ω*t/2))⁻¹ := by
  simp_rw [drivenKernel,integral_const_mul]
  have h := integral_sub_right_eq_self (μ:=volume)
    (fun y => kernel Ω t y y) (center Ω f)
  change (∫ y, kernel Ω t (y-center Ω f) (y-center Ω f)) =
    (∫ y, kernel Ω t y y) at h
  rw [h,kernel_trace hΩ ht]

theorem driven_diag_integrable {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f : ℝ) :
    Integrable (fun x => drivenKernel Ω t f x x) := by
  unfold drivenKernel
  exact ((kernel_diag_integrable hΩ ht).comp_sub_right (center Ω f)).const_mul _

/-- If t is the longest of n+1 heat intervals, the true translated oscillator
trace grows at most linearly in n+1. One such factor per physical mode will
give only polynomial growth in the ordered spin-flip sum. -/
theorem driven_long_interval_trace_bound {Ω β t : ℝ} (hΩ : 0<Ω) (hβ : 0<β) (ht : 0<t)
    (n : ℕ) (htβ : t≤β) (hmax : β ≤ (n+1 : ℕ)*t) (f : ℝ) :
    (∫ x, drivenKernel Ω t f x x) ≤
      (Real.exp (β*f^2/(2*Ω^2))/(Ω*β))*((n:ℝ)+1) := by
  have hO : 0 < Ω*β := mul_pos hΩ hβ
  have hB : 0 ≤ f^2/(2*Ω^2) := by positivity
  have he : Real.exp (t*f^2/(2*Ω^2)) ≤ Real.exp (β*f^2/(2*Ω^2)) := by
    apply Real.exp_le_exp.mpr
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      (mul_le_mul_of_nonneg_right htβ (sq_nonneg f))
  have hs : Ω*t ≤ 2*Real.sinh (Ω*t/2) := by
    have h := Real.self_le_sinh_iff.mpr (show 0 ≤ Ω*t/2 by positivity)
    linarith
  have hM : Ω*β ≤ ((n:ℝ)+1) * (2*Real.sinh (Ω*t/2)) := by
    calc
      Ω*β ≤ Ω*(((n:ℝ)+1)*t) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmax) hΩ.le
      _ = ((n:ℝ)+1)*(Ω*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hd : 0 < 2*Real.sinh (Ω*t/2) := lt_of_lt_of_le (mul_pos hΩ ht) hs
  have hD : (2*Real.sinh (Ω*t/2))⁻¹ ≤ ((n:ℝ)+1)/(Ω*β) := by
    rw [inv_eq_one_div,div_le_div_iff₀ hd hO,one_mul]
    exact hM
  rw [driven_diag_trace hΩ ht]
  calc
    _ ≤ Real.exp (β*f^2/(2*Ω^2))*(((n:ℝ)+1)/(Ω*β)) :=
      mul_le_mul he hD (by positivity) (by positivity)
    _ = _ := by ring

theorem driven_bath_long_interval_bound {J : Type*} [Fintype J]
    {Ω f : J → ℝ} {β t : ℝ} (hΩ : ∀ j, 0<Ω j) (hβ : 0<β) (ht : 0<t)
    (n : ℕ) (htβ : t≤β) (hmax : β ≤ (n+1 : ℕ)*t) :
    (∏ j, ∫ x, drivenKernel (Ω j) t (f j) x x) ≤
      (∏ j, Real.exp (β*(f j)^2/(2*(Ω j)^2))/((Ω j)*β)) * ((n:ℝ)+1)^(Fintype.card J) := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro j _
    rw [driven_diag_trace (hΩ j) ht]
    have ho := hΩ j
    have hs : 0<Real.sinh (Ω j*t/2) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  · exact fun j _ => driven_long_interval_trace_bound (hΩ j) hβ ht n htβ hmax (f j)

private theorem one_add_nat_le_pow_two (n : ℕ) : ((n:ℝ)+1) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n hn =>
      have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      rw [pow_succ, Nat.cast_succ]
      linarith

/-- The actual ordered-time factorial wins against the polynomial finite
oscillator trace costs. Weight may already include the coupling and flip rate. -/
theorem ordered_word_series_absolute (d : ℕ) {M W : ℝ} (hM : 0≤M) (hW : 0≤W)
    {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ M*((n:ℝ)+1)^d*(W^n/(n.factorial : ℝ))) :
    Summable (fun n => |a n|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ ((Real.summable_pow_div_factorial
    ((2:ℝ)^d*W)).mul_left M)
  intro n
  refine (ha n).trans ?_
  have hn : ((n:ℝ)+1)^d ≤ ((2:ℝ)^n)^d :=
    pow_le_pow_left₀ (by positivity) (one_add_nat_le_pow_two n) _
  calc
    _ ≤ M*((2:ℝ)^n)^d*(W^n/(n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hM) (by positivity)
    _ = M*(((2:ℝ)^d*W)^n/(n.factorial : ℝ)) := by
      rw [←pow_mul, Nat.mul_comm n d, pow_mul, mul_pow]
      ring

#print axioms orderedVolume_factorial
#print axioms driven_diag_trace
#print axioms driven_bath_long_interval_bound
#print axioms ordered_word_series_absolute

end SK.PhysicalRenewal.Mehl
