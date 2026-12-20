module
public import SKWeightedLog

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def featureCap (γ : ℝ) (s : Finset ℕ) (i : CutIndex n s) :=
  (n:ℝ)^γ * (1/2:ℝ)^i.1.val * multiCoeff (fun _ _ => 1) i.2

theorem feature_bound (ha : ∀ i, a i ∈ Set.Icc (1:ℝ) 2) (β γ : ℝ) (s : Finset ℕ)
    (i : CutIndex n s) (p : History n) :
    |sliceLoad id β γ a s i p| ≤ featureCap γ s i := by
  rw [sliceLoad,featureCap,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^γ),abs_of_nonneg (zero_le_one.trans (ha _).1),
    abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(i.1.val+1))]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_ (abs_nonneg _) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (ha _).2 (by positivity)).trans_eq (by ring)
  simp only [multiCoeff,abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg n)]
  exact div_le_div_of_nonneg_right (mean_abs ..) (Real.sqrt_nonneg _)

theorem feature_squares (hn : 0 < n) (h : γ ≤ 1/2) (s : Finset ℕ) :
    (∑ i : CutIndex n s, featureCap γ s i ^ 2) ≤ (n:ℝ)*2 := by
  have l (j : s) :
      (∑ u : TensorIndex n (j.val+1), featureCap γ s ⟨j,u⟩ ^ 2) ≤ (n:ℝ) * (1/2:ℝ)^j.val := by
    simp only [featureCap,mul_pow,← Finset.mul_sum]
    have a : (∑ u : TensorIndex n (j.val+1), multiCoeff (fun _ _ => 1) u ^ 2) = 1 := by
      simp only [sq,tensor_dot]
      simp [hn.ne']
    rw [a,mul_one,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
        (by push_cast;linarith : γ * (↑(2:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [Fintype.sum_sigma]
  refine (sum_le_sum (s:=Finset.univ) (fun j _ => l j)).trans ?_
  rw [← Finset.mul_sum,Finset.univ_eq_attach,Finset.sum_attach s (fun i => (1/2:ℝ)^i)]
  exact mul_le_mul_of_nonneg_left
    ((half_price.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq half_price.tsum_eq)
    (by positivity)

-- REPORTS
end SK
end
end
#check SK.feature_bound
#print axioms SK.feature_bound
#check SK.feature_squares
#print axioms SK.feature_squares
