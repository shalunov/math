module
public import SKCommonLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

theorem power_pair_transform (β : ℝ) (k : ℕ) (p q : History n) (a b : ℝ) :
    (∫ h, Real.exp (a*tensorSource β h p + b*tensorSource β h q) ∂tensorLaw n k) =
    Real.exp ((a^2*staticCoord β (p,p)^k + 2*a*b*staticCoord β (p,q)^k +
      b^2*staticCoord β (q,q)^k)/2) := by
  let A := multiCoeff (k:=k) (fun _ i => timeMean β i p)
  let B := multiCoeff (k:=k) (fun _ i => timeMean β i q)
  have f (h : TensorSample n k) :
      a*tensorSource β h p + b*tensorSource β h q = ∑ i, (a*A i + b*B i)*h i := by
    unfold tensorSource tensorForm A B
    simp only [Finset.mul_sum,add_mul,← mul_assoc,sum_add_distrib]
  simp_rw [f]
  rw [tensor_mgf,← scalar_tensor,← scalar_tensor,← scalar_tensor]
  congr 2
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold A B;ring

def seriesCap (γ : ℝ) (g : PowerDraw n) := (n:ℝ)^(γ+1/2)*(8+extraBill g)

theorem price_average (hn : 0 < n) (γ : ℝ) :
    Integrable (seriesCap γ) (powerLaw n) ∧
    (∫ g, seriesCap γ g ∂powerLaw n) ≤ (n:ℝ)^(γ+1/2)*12 := by
  obtain ⟨_,i,l⟩ := common_average hn
  refine ⟨((integrable_const (8:ℝ)).add i).const_mul _,?_⟩
  unfold seriesCap
  rw [integral_const_mul,integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.exp_le_one_iff.mpr (show -(n:ℝ) ≤ 0 by simp)]

theorem common_log_price (hn : 0 < n) (β γ : ℝ) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) :
    ∀ᵐ g ∂powerLaw n, ∀ μ : Measure (History n), IsProbabilityMeasure μ →
      |Real.log (expoZ μ (commonTilt β γ a g))| ≤ seriesCap γ g := by
  filter_upwards [(common_average hn).1] with g u
  intro μ i
  have r (p : History n) : |commonTilt β γ a g p| ≤ seriesCap γ g :=
    (common_price hn a ha g u β γ p).2
  exact log_expo_bound ⟨common_meas β γ a g,_,r⟩ r

theorem small_powers {γ : ℝ} (h : γ < 1/2) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ g : PowerDraw n, g ∉ badPowers n → seriesCap γ g ≤ n*r/4 := by
  have a := (tendsto_rpow_neg_atTop (show 0 < 1/2-γ by linarith)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,a.eventually (gt_mem_nhds
    (show (0:ℝ) < r/36 by positivity))] with n hn t g m
  change (n:ℝ)^(-(1/2-γ)) < r/36 at t
  have j : extraBill g < 1 := lt_of_not_ge (fun e => m (Or.inr e))
  rw [seriesCap,show γ+1/2 = 1+ -(1/2-γ) by ring,Real.rpow_add (by positivity),
    Real.rpow_one,mul_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (by linarith : 8+extraBill g ≤ 9)
    (by positivity : 0 ≤ (n:ℝ)^(-(1/2-γ)))).trans (by linarith)

-- REPORTS
end SK
end
end
#check SK.power_pair_transform
#print axioms SK.power_pair_transform
#check SK.price_average
#print axioms SK.price_average
#check SK.common_log_price
#print axioms SK.common_log_price
#check SK.small_powers
#print axioms SK.small_powers
