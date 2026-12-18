module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.CutMatrix
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {β Γ s : ℝ} {R : ℕ}
def reward (g : Couplings n p) (t s : ℝ) (x : Spin n) :=
  U g x + if high g t x then s*n else 0
def partition (β Γ : ℝ) (V : Spin n → ℝ) :=
  trace (exp (op (β • V) (β*Γ))) / (2:ℝ)^n
def Zs (β Γ t s : ℝ) (g : Couplings n p) := partition β Γ (reward g t s)

theorem partition_pos (β Γ : ℝ) (V : Spin n → ℝ) : 0 < partition β Γ V := by
  have hh := (trExp_bounds (op_symm (β • V) (β*Γ))).1
  rw [card_spin] at hh
  exact div_pos (lt_of_lt_of_le (by positivity) hh) (by positivity)

theorem op_gibbs (β Γ : ℝ) (g : Couplings n p) : op (β • U g) (β*Γ) = gibbs β Γ g := by
  unfold op gibbs H
  rw [neg_smul,smul_neg,neg_neg,smul_add,smul_smul]
  congr 1
  ext x y
  simp [diagonal_apply]

theorem partition_U (β Γ : ℝ) (g : Couplings n p) : partition β Γ (U g) = Z β Γ g := by
  rw [partition,op_gibbs]; rfl

theorem no_reward (β Γ t : ℝ) (g : Couplings n p) : Zs β Γ t 0 g = Z β Γ g := by
  rw [Zs,show reward g t 0 = U g by funext x; simp [reward],partition_U]

theorem free_op (n : ℕ) (Γ : ℝ) (hβ : 0 ≤ β) :
    trace (exp (op (0 : Spin n → ℝ) (β*Γ))) / (2:ℝ)^n = Real.exp (n*free β Γ) := by
  have he : U (0 : Couplings n 1) = 0 := by funext x; simp [U]
  have hh := partition_U β Γ (0 : Couplings n 1)
  rw [he,partition,smul_zero,Z_free n 1 Γ hβ] at hh
  rw [free,Real.exp_nat_mul,Real.exp_log (Real.cosh_pos _)]
  exact hh

theorem finite_cut (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (s : ℝ)
    {g : Couplings n p} (h : narrow (high g t) R) :
    Zs β Γ t s g ≤ Real.exp (β*Γ*(2*Real.sqrt (n*(R:ℝ)))) *
      (Real.exp (n*(β*s))*Z β 0 g + Real.exp (n*(β*t+free β Γ))) := by
  let V := β • reward g t s
  let f := fun x => n*(β*s)+β*U g x
  have hi (x) (hx : high g t x) : V x ≤ f x := by
    simp only [V,f,Pi.smul_apply,smul_eq_mul,reward,if_pos hx]
    exact le_of_eq (by ring)
  have hl (x) (hx : ¬high g t x) : V x ≤ n*(β*t) := by
    simp only [V,Pi.smul_apply,smul_eq_mul,reward,if_neg hx,add_zero]
    exact (mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le hβ).trans_eq (by ring)
  have hh := (restore h V (mul_nonneg hβ hΓ)).trans
    (mul_le_mul_of_nonneg_left (trimmed _ V f (β*Γ) (n*(β*t)) hi hl) (Real.exp_pos _).le)
  refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
  rw [mul_div_assoc,add_div,mul_div_assoc (Real.exp (n*(β*t))),free_op n Γ hβ,Z_static]
  rw [mul_add (n:ℝ) (β*t),Real.exp_add (n*(β*t))]
  simp only [f,Real.exp_add,← mul_sum,mul_div_assoc]
end Paper3.Cut
