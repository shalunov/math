module
public import SKPowerTensor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

abbrev Corners (n k : ℕ) := Fin k → Cube n
def cornerCoeff (x : Corners n k) := multiCoeff (fun j => s (x j))
def cornerVal (x : Corners n k) (g : TensorSample n k) := tensorForm (fun j => s (x j)) g

theorem corner_sq (hn : 0 < n) (x : Corners n k) :
    ∑ u, cornerCoeff x u ^ 2 = 1 := by
  simp only [cornerCoeff,sq,tensor_dot]
  have t (j : Fin k) (i : Fin n) : s (x j) i * s (x j) i = 1 := by
    unfold s;split <;> norm_num
  simp [t,hn.ne']

theorem corner_card (n k : ℕ) : (Fintype.card (Corners n k):ℝ) ≤ Real.exp (k*n) := by
  simp only [Corners,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem source_average (g : TensorSample n k) (β : ℝ) (p : History n) :
    tensorSource β g p =
    ∫ t : Fin k → ℝ, cornerVal (fun j => spinPath p (β*t j)) g ∂Measure.pi (fun _ => clock) := by
  let μ : Measure (Fin k → ℝ) := Measure.pi fun _ => clock
  have : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let f := fun (u : TensorIndex n k) (j : Fin k) (t : ℝ) => spin p (u j) (β*t) / Real.sqrt n
  have i (u : TensorIndex n k) : Integrable (fun t : Fin k → ℝ => ∏ j, f u j (t j)) μ := by
    have m (j : Fin k) : Measurable (fun t : Fin k → ℝ => f u j (t j)) :=
      ((spin_joint n (u j)).comp (measurable_const.prodMk
        (measurable_const.mul (measurable_pi_apply j)))).div_const _
    refine tame_int ⟨Finset.measurable_fun_prod _ (fun j _ => m j), (1 / Real.sqrt n)^k,fun t => ?_⟩
    simp [abs_prod,f,abs_div,abs_spin,abs_of_nonneg (Real.sqrt_nonneg _)]
  change (∑ u, (∏ j, timeMean β (u j) p / Real.sqrt n) * g u) =
    ∫ t, ∑ u, (∏ j, f u j (t j)) * g u ∂μ
  rw [integral_finsetSum _ (fun u _ => (i u).mul_const _)]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_mul_const,integral_fintype_prod_eq_prod (f u)]
  simp only [timeMean,f,integral_div]

theorem source_cap (g : TensorSample n k) (β : ℝ) {b : ℝ}
    (h : ∀ x, |cornerVal x g| ≤ b) (p : History n) : |tensorSource β g p| ≤ b := by
  rw [source_average,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=b) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact h _

-- REPORTS
end SK
end
end
#check SK.corner_sq
#print axioms SK.corner_sq
#check SK.corner_card
#print axioms SK.corner_card
#check SK.source_average
#print axioms SK.source_average
#check SK.source_cap
#print axioms SK.source_cap
