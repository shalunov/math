module

public import Paper3.VertexMean
public import Paper3.OverlapCount
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {d : ℝ}
theorem expansion (n p : ℕ) (t : ℝ) :
    second n p t = ∑ x, ∑ y, ∫ g, hit t x g * hit t y g ∂disorder n p := by
  have hi (x y : Spin n) := ((hit_B p x t).mul (hit_B p y t)).int (disorder n p)
  unfold second Y
  simp_rw [sq,sum_mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  exact sum_congr rfl fun x _ => integral_finsetSum _ (fun y _ => hi x y)

theorem Guard.pair (hg : Guard p t d) (hn : 0 < n) (ht : 0 ≤ t) (x y : Spin n) :
    (∫ g, hit t x g * hit t y g ∂disorder n p) ≤
    Real.exp (n*(-2*t^2+d)) * Real.exp (n*rate |overlap x y|) := by
  refine (joint hn p x y ht).trans ?_
  have hh := mul_le_mul_of_nonneg_left (hg _ (admissible hn x y)) (Nat.cast_nonneg (α:=ℝ) n)
  rw [← Real.exp_add,Real.exp_le_exp]
  have e : -(2*n*t^2)/(1+|overlap x y|^p) =
      n * (cost p (t^2) |overlap x y| - 2*t^2) := by
    unfold cost
    field_simp
    ring
  rw [e]
  linarith

theorem Guard.bound (hg : Guard p t d) (hn : 0 < n) (ht : 0 ≤ t) :
    second n p t ≤ (n+1:ℝ) * Real.exp (n*(2*(Real.log 2-t^2)+d)) := by
  rw [expansion]
  have hh (x : Spin n) := (sum_le_sum (s:=univ) (fun y _ => hg.pair hn ht x y)).trans
    ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (all_weights hn x) (Real.exp_pos _).le))
  refine (sum_le_sum (s:=univ) (fun x _ => hh x)).trans_eq ?_
  rw [sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ)^n = Real.exp (n*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],
    show n*(2*(Real.log 2-t^2)+d) = n*Real.log 2+(n*(-2*t^2+d)+n*Real.log 2) by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem jensen (n p : ℕ) (t : ℝ) : (mean n p t)^2 ≤ second n p t := by
  let b := mean n p t
  have hi := ((YB n p t).int (disorder n p)).const_mul (2*b)
  have hh := integral_mono (hi.sub (integrable_const (b^2))) ((YsqB n p t).int (disorder n p))
    (by intro g; dsimp; nlinarith [sq_nonneg (Y t g-b)])
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hi (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,← mean,← second] at hh
  unfold b at hh
  linarith

theorem polynomial {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)+1 ≤ Real.exp (n*u) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/u^2))]
    with n hn
  have he := (div_le_iff₀ (by positivity : 0 < u^2)).mp hn
  have hh := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (n*u/2)) 2
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(n*u/2)=n*u by push_cast; ring] at hh
  nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) n) hu.le]
end Paper3.High
