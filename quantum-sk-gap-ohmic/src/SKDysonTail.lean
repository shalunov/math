module
public import SKDuhamel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
def tailD (d : Cube n → ℝ) (Γ β C s : ℝ) (k : ℕ) :=
  Real.exp (sizeD d * (β-s)) * C * ((n:ℝ)*|Γ|)^k / k.factorial * (β-s)^k

def major (d : Cube n → ℝ) (Γ β C s : ℝ) (k : ℕ) :=
  Real.exp (sizeD d * (β-s)) * C * ((n:ℝ)*|Γ|)^k / k.factorial * |Γ|

variable {d : Cube n → ℝ} {Γ β C s t : ℝ} {k : ℕ}

theorem tail_nn (d : Cube n → ℝ) (Γ : ℝ) (hc : 0 ≤ C) (hs : s ≤ β) (k : ℕ) :
    0 ≤ tailD d Γ β C s k := by
  unfold tailD
  have e := sub_nonneg.mpr hs
  positivity

theorem tail_arc (x : Cube n) (hc : 0 ≤ C) (st : s ≤ t) (tb : t ≤ β) (k : ℕ) :
    stay d s t x * tailD d Γ β C t k ≤
      Real.exp (sizeD d * (β-s)) * C * ((n:ℝ)*|Γ|)^k / k.factorial * (β-t)^k := by
  refine (mul_le_mul_of_nonneg_right (stay_upper x st) (tail_nn d Γ hc tb _)).trans_eq ?_
  unfold tailD
  rw [show sizeD d * (β-s) = sizeD d * (t-s) + sizeD d * (β-t) by ring,Real.exp_add]
  ring

theorem tail_integral (d : Cube n → ℝ) (Γ β C s t : ℝ) (k : ℕ) :
    (Real.exp (sizeD d * (β-s)) * C * ((n:ℝ)*|Γ|)^(k+1) /
      (k+1).factorial * (β-t)^(k+1)) +
    n * (∫ u in s..t, major d Γ β C s k * (β-u)^k) =
      tailD d Γ β C s (k+1) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ k) β,integral_pow]
  unfold major tailD
  rw [Nat.factorial_succ,pow_succ ((n:ℝ)*|Γ|)]
  push_cast
  have hk : (0:ℝ) < k.factorial := by positivity
  field_simp
  ring

theorem tail_zero (d : Cube n → ℝ) (Γ β C s : ℝ) :
    Tendsto (tailD d Γ β C s) atTop (𝓝 0) := by
  have h := ((Real.summable_pow_div_factorial ((n:ℝ)*|Γ| *(β-s))).tendsto_atTop_zero).const_mul
    (Real.exp (sizeD d * (β-s)) * C)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [tailD,mul_pow]
  ring

theorem advance_error (x y : Cube n) (A : Mat (Cube n)) (m : Plan n)
    (hs : 0 ≤ s) (st : s ≤ t) (h : ordered β t m) (hc : 0 ≤ C)
    (endE : ‖truncDy d Γ β t x y m (k+1) - A x y‖ ≤ tailD d Γ β C t (k+1))
    (inner : ∀ u ∈ Ioc s t, ∀ z, ‖truncDy d Γ β u z y m k -
      (propM d Γ u t * A) z y‖ ≤ tailD d Γ β C u k) :
    ‖truncDy d Γ β s x y m (k+1) - (propM d Γ s t * A) x y‖ ≤ tailD d Γ β C s (k+1) := by
  rw [trunc_cut d Γ x y hs st h,dyson_arc,add_sub_add_comm,← mul_sub,← sum_sub_distrib,
    ← tail_integral d Γ β C s t k]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ stay d s t x from (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left endE (Real.exp_pos _).le).trans
      (tail_arc x hc st (ordered_end h) _)
  · refine (norm_sum_le _ _).trans ?_
    rw [show (n : ℝ) = ((univ : Finset (Fin n)).card : ℝ) by simp,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    rw [← intervalIntegral.integral_sub (trunc_bnd_int d Γ x y hs st h k i)
      (flow_int d Γ s t x y A i)]
    refine intervalIntegral.norm_integral_le_of_norm_le st
      (Eventually.of_forall fun u hu => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (show 0 < stay d s u x from Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (inner u hu _) (mul_nonneg
      (Real.exp_pos _).le (abs_nonneg _))).trans
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (tail_arc x hc hu.1.le
      (hu.2.trans (ordered_end h)) k) (abs_nonneg Γ)).trans_eq ?_
    unfold major
    ring

-- REPORTS
end SK
end
end
#check SK.tail_nn
#print axioms SK.tail_nn
#check SK.tail_arc
#print axioms SK.tail_arc
#check SK.tail_integral
#print axioms SK.tail_integral
#check SK.tail_zero
#print axioms SK.tail_zero
#check SK.advance_error
#print axioms SK.advance_error
