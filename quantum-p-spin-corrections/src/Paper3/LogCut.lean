module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Rewarded
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {β Γ s : ℝ} {R k : ℕ} {D : ℝ}
def sample (β Γ : ℝ) (g : Couplings n p) := Real.log (Z β Γ g)/n
def value (β Γ t s : ℝ) (g : Couplings n p) := Real.log (Zs β Γ t s g)/n
def ceiling (β Γ t s b : ℝ) := max (b+β*s) (β*t+free β Γ)
def loss (β Γ : ℝ) (n R : ℕ) := 2*β*Γ*Real.sqrt (R/(n:ℝ)) + Real.log 2/n
def limitLoss (β Γ : ℝ) (k : ℕ) (D : ℝ) (p : ℕ) := 2*β*Γ*Real.sqrt (k*D/p)

theorem value_zero (β Γ t : ℝ) (g : Couplings n p) : value β Γ t 0 g = sample β Γ g := by
  rw [value,no_reward,sample]

theorem reward_mono (hβ : 0 ≤ β) (hs : 0 ≤ s) (Γ t : ℝ) (g : Couplings n p) :
    Z β Γ g ≤ Zs β Γ t s g := by
  rw [← partition_U,Zs,partition,partition]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := perturb (D:=0) (op_symm (β • U g) (β*Γ)) (op_symm (β • reward g t s) (β*Γ))
  rw [Real.exp_zero,one_mul] at hh
  apply hh
  intro v
  rw [zero_mul,zero_add,op_form,op_form]
  apply add_le_add_left
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Pi.smul_apply,smul_eq_mul,reward]
  apply mul_le_mul_of_nonneg_left _ hβ
  exact le_add_of_nonneg_right (by split <;> positivity)

theorem sqrt_scale (hn : 0 < n) (R : ℕ) :
    Real.sqrt (n*(R:ℝ)) = n*Real.sqrt (R/(n:ℝ)) := by
  have hh : (n:ℝ)*R = (n:ℝ)^2*(R/(n:ℝ)) := by field_simp
  rw [hh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg n)]

theorem log_cut (hn : 0 < n) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (s : ℝ)
    {g : Couplings n p} (h : narrow (high g t) R) :
    value β Γ t s g ≤ ceiling β Γ t s (sample β 0 g) + loss β Γ n R := by
  let a := ceiling β Γ t s (sample β 0 g)
  have hn' : (0:ℝ)<n := by positivity
  have hx : Real.exp (n*(β*s))*Z β 0 g ≤ Real.exp (n*a) := by
    have h₁ : sample β 0 g+β*s ≤ a := le_max_left _ _
    have h₂ := mul_le_mul_of_nonneg_left h₁ hn'.le
    rw [sample,mul_add,mul_div_cancel₀ _ hn'.ne'] at h₂
    calc
      _ = Real.exp (Real.log (Z β 0 g)+n*(β*s)) := by
        rw [Real.exp_add,Real.exp_log (Z_pos _ _ _),mul_comm]
      _ ≤ _ := Real.exp_le_exp.mpr h₂
  have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show β*t+free β Γ ≤ a from le_max_right _ _) hn'.le)
  have hh := (finite_cut hβ hΓ s h).trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) (Real.exp_pos _).le)
  have hz := Real.log_le_log (partition_pos _ _ _) hh
  rw [← two_mul,Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,sqrt_scale hn] at hz
  change Real.log (Zs β Γ t s g)/n ≤ a + loss β Γ n R
  rw [div_le_iff₀ hn',loss,add_mul,add_mul,div_mul_cancel₀ _ hn'.ne']
  unfold Zs; linarith

theorem Valid.loss_limit (h : Valid t k D p) (β Γ : ℝ) :
    Tendsto (fun n => loss β Γ n (k*spacing D n p)) atTop (𝓝 (limitLoss β Γ k D p)) := by
  have hh : Tendsto (fun n : ℕ => Real.log 2/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_zero,limitLoss,loss] using (h.radius.sqrt.const_mul (2*β*Γ)).add hh

theorem loss_formula (β Γ : ℝ) (k : ℕ) (hD : 0 < D) (p : ℕ) :
    limitLoss β Γ k D p = 2*β*Γ*Real.sqrt (k*D)/Real.sqrt p := by
  rw [limitLoss,Real.sqrt_div (by positivity),mul_div_assoc]
end Paper3.Cut
