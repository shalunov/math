module

public import Paper3.CrossDecay
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
def quadraticWeight (w v : Paths n) (z : Time) := Real.exp ((n:ℝ)/2 * crossQ w v z ^ 2)

theorem quadratic_int (w v : Paths n) (β : ℝ) : Integrable (quadraticWeight w v) (area β) :=
  (((cross_power w v 2).cm ((n:ℝ)/2)).es).int _

theorem weighted_exp (hp : 2 ≤ p) (a b x : ℝ) (hb : 0 ≤ b) (hx : |x| ≤ 1) :
    Real.exp a * (b*x^p + (1-a)*|x|^(p-2)) ≤ Real.exp (b*x^2) := by
  have he : x^p ≤ x^2*|x|^(p-2) := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_pow,← sq_abs,← pow_add,Nat.add_sub_of_le hp]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*x^2-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,show a+(b*x^2-a)=b*x^2 by ring] at hh
  calc
    _ ≤ Real.exp a * ((b*x^2-a+1)*|x|^(p-2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
      linarith [mul_le_mul_of_nonneg_left he hb]
    _ ≤ Real.exp (b*x^2) * |x|^(p-2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (abs_nonneg _) hx)

theorem cross_exp (hp : 2 ≤ p) (β : ℝ) (w v : Paths n)
    (h : (∫ z, |crossQ w v z| ^ (p-2) ∂area β) ≤ 1) :
    Real.exp (actionCov p β w v) ≤
      Real.exp 1 + ∫ z, quadraticWeight w v z ∂area β := by
  let a := actionCov p β w v
  rcases le_total a 1 with ha|ha
  · exact (Real.exp_le_exp.mpr ha).trans
      (le_add_of_nonneg_right (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hi := ((cross_power w v p).int (area β)).const_mul ((n:ℝ)/2)
  have hj := (cross_int β (p-2) w v).const_mul (1-a)
  have ht := integral_mono ((hi.add hj).const_mul (Real.exp a)) (quadratic_int w v β)
    (fun z => weighted_exp hp a _ _ (by positivity) (cross_abs w v z))
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul,
    ← cross_integral] at ht
  refine le_trans ?_ (ht.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  apply le_mul_of_one_le_right (Real.exp_pos a).le
  change 1 ≤ a + _
  linarith [mul_le_mul_of_nonpos_left h (sub_nonpos.mpr ha)]

def turns (s : Spin n) (w : Paths n) : Paths n := fun i => if s i then w i else reflect (w i)

theorem turned_value (s : Spin n) (w : Paths n) (i : Fin n) (t : ℝ) :
    pm (Paper3.value (turns s w i) t) = spin s i * pm (Paper3.value (w i) t) := by
  unfold turns spin
  split <;> simp [flip_value]

theorem quadratic_sum (hn : 0 < n) (w v : Paths n) (z : Time) :
    (∑ s : Spin n, quadraticWeight (turns s w) v z) ≤ (2:ℝ)^n*(n+1:ℝ) := by
  let x : Spin n := fun i => decide (Paper3.value (w i) z.1 = Paper3.value (v i) z.2)
  have hh (i : Fin n) : spin x i = pm (Paper3.value (w i) z.1)*pm (Paper3.value (v i) z.2) := by
    unfold spin x
    cases Paper3.value (w i) z.1 <;> cases Paper3.value (v i) z.2 <;> norm_num [pm]
  refine le_trans ?_ (High.all_weights hn x)
  apply sum_le_sum
  intro s _
  have hx : crossQ (turns s w) v z = overlap x s := by
    unfold crossQ overlap
    congr 1
    exact sum_congr rfl fun i _ => by rw [turned_value,hh];ring
  rw [quadraticWeight,hx,Real.exp_le_exp]
  have ht := High.quadratic (High.admissible hn x s)
  rw [sq_abs] at ht
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
end Paper3.Lap
