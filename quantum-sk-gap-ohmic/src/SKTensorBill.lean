module
public import SKTensorCorners

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

theorem corner_mgf (hn : 0 < n) (x : Corners n k) (t : ℝ) :
    (∫ g, Real.exp (t * cornerVal x g) ∂tensorLaw n k) = Real.exp (t^2 / 2) := by
  have j := tensor_mgf (fun u => t * cornerCoeff x u)
  simp only [mul_pow,← Finset.mul_sum,corner_sq hn,mul_one] at j
  simp only [cornerVal,tensorForm,Finset.mul_sum,← mul_assoc]
  exact j

theorem corner_int (hn : 0 < n) (x : Corners n k) (t : ℝ) :
    Integrable (fun g => Real.exp (t * cornerVal x g)) (tensorLaw n k) := by
  by_contra a
  exact (Real.exp_pos _).ne' ((corner_mgf hn x t).symm.trans (integral_undef a))

def tensorBill (g : TensorSample n k) :=
  Real.exp (-((k:ℝ)+2)*n) * ∑ x : Corners n k,
    (Real.exp (Real.sqrt n * cornerVal x g) + Real.exp (-Real.sqrt n * cornerVal x g))

theorem bill_pos (g : TensorSample n k) : 0 ≤ tensorBill g := by unfold tensorBill;positivity

theorem bill_int (hn : 0 < n) (k : ℕ) : Integrable tensorBill (tensorLaw n k) :=
  (integrable_finsetSum _ (fun x _ => (corner_int hn x (Real.sqrt n)).add
    (corner_int hn x (-Real.sqrt n)))).const_mul _

theorem bill_average (hn : 0 < n) (k : ℕ) :
    (∫ g, tensorBill g ∂tensorLaw n k) ≤ 2*Real.exp (-(n:ℝ)) := by
  unfold tensorBill
  rw [integral_const_mul,integral_finsetSum (f:=fun x : Corners n k => fun g => Real.exp (Real.sqrt n * cornerVal x g) + Real.exp (-Real.sqrt n * cornerVal x g)) _ (fun x _ =>
    (corner_int hn x (Real.sqrt n)).add (corner_int hn x (-Real.sqrt n)))]
  simp_rw [integral_add (corner_int hn _ _) (corner_int hn _ _),corner_mgf hn,
    neg_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (corner_card n k)
    (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [← two_mul,← mul_assoc,← Real.exp_add,mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

theorem paid_corner (hn : 0 < n) (g : TensorSample n k) (x : Corners n k) :
    |cornerVal x g| ≤ ((k:ℝ)+2+tensorBill g)*Real.sqrt n := by
  have p := Real.sqrt_nonneg n
  have j := Finset.single_le_sum (f:=fun y : Corners n k =>
    Real.exp (Real.sqrt n * cornerVal y g) + Real.exp (-Real.sqrt n * cornerVal y g))
    (fun _ _ => by positivity) (Finset.mem_univ x)
  have a : Real.exp (Real.sqrt n * |cornerVal x g|) ≤
      Real.exp (Real.sqrt n * cornerVal x g) + Real.exp (-Real.sqrt n * cornerVal x g) := by
    rcases le_total 0 (cornerVal x g) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have e := mul_le_mul_of_nonneg_left (a.trans j) (Real.exp_pos (-((k:ℝ)+2)*n)).le
  rw [← Real.exp_add] at e
  have l := (Real.add_one_le_exp _).trans e
  change _ ≤ tensorBill g at l
  have v := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n by exact_mod_cast hn) (bill_pos g)
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ))),
    mul_left_comm (Real.sqrt n) _ (Real.sqrt n),Real.mul_self_sqrt (Nat.cast_nonneg n)]
  linarith

-- REPORTS
end SK
end
end
#check SK.corner_mgf
#print axioms SK.corner_mgf
#check SK.corner_int
#print axioms SK.corner_int
#check SK.bill_pos
#print axioms SK.bill_pos
#check SK.bill_int
#print axioms SK.bill_int
#check SK.bill_average
#print axioms SK.bill_average
#check SK.paid_corner
#print axioms SK.paid_corner
