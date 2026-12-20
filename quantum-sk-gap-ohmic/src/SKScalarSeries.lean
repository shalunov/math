module
public import SKWeightedBill

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

abbrev PowerDraw (n : ℕ) := ∀ k : ℕ, TensorSample n (k+1)
def randomBill (k : ℕ) (g : PowerDraw n) := (1/2:ℝ)^k*tensorBill (g k)
def extraBill (g : PowerDraw n) := ∑' k, randomBill k g
def commonTerm (β : ℝ) (a : ℕ → ℝ) (g : PowerDraw n) (p : History n) (k : ℕ) :=
  (1/2:ℝ)^(k+1) * a k * tensorSource β (g k) p
def commonTilt (β γ : ℝ) (a : ℕ → ℝ) (g : PowerDraw n) (p : History n) :=
  (n:ℝ)^γ * ∑' k, commonTerm β a g p k

theorem random_pos (k : ℕ) (g : PowerDraw n) : 0 ≤ randomBill k g :=
  mul_nonneg (by positivity) (bill_pos _)

theorem bill_meas (k : ℕ) (n : ℕ) : Measurable (randomBill (n:=n) k) := by
  unfold randomBill tensorBill cornerVal tensorForm
  fun_prop

theorem common_meas (β γ : ℝ) (a : ℕ → ℝ) (g : PowerDraw n) :
    Measurable (commonTilt β γ a g) :=
  by
    unfold commonTilt commonTerm tensorSource tensorForm multiCoeff
    refine measurable_const.mul (Measurable.tsum fun k => measurable_const.mul ?_)
    exact Finset.measurable_fun_sum _ fun u _ => (Finset.measurable_fun_prod _
      fun j _ => (mean_tame β (u j)).1.div_const _).mul_const _

theorem term_price (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (g : PowerDraw n) (β : ℝ) (p : History n) (k : ℕ) :
    ‖commonTerm β a g p k‖ ≤ ((1/2:ℝ)^k*(k+3)+randomBill k g)*Real.sqrt n := by
  have e := source_cap (g k) β (paid_corner hn (g k)) p
  rw [commonTerm,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(k+1)),
    abs_of_nonneg (zero_le_one.trans (ha k).1)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha k).2 (by positivity))
    e (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold randomBill
  push_cast
  ring

theorem common_price (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (g : PowerDraw n) (r : Summable (fun k => randomBill k g)) (β γ : ℝ) (p : History n) :
    Summable (fun k => ‖commonTerm β a g p k‖) ∧
    |commonTilt β γ a g p| ≤ (n:ℝ)^(γ+1/2)*(8+extraBill g) := by
  have t := (base_price.add r.hasSum).mul_right (Real.sqrt n)
  have u := t.summable.of_nonneg_of_le (fun k => norm_nonneg _) (term_price hn a ha g β p)
  refine ⟨u,?_⟩
  have l := u.of_norm.hasSum.norm_le_of_bounded t (term_price hn a ha g β p)
  rw [Real.norm_eq_abs] at l
  rw [commonTilt,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^γ),
    Real.rpow_add (by positivity),← Real.sqrt_eq_rpow,mul_assoc,mul_comm (Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left l (by positivity)

-- REPORTS
end SK
end
end
#check SK.random_pos
#print axioms SK.random_pos
#check SK.bill_meas
#print axioms SK.bill_meas
#check SK.common_meas
#print axioms SK.common_meas
#check SK.term_price
#print axioms SK.term_price
#check SK.common_price
#print axioms SK.common_price
