module
public import SKTFirstVariation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def cgfBudget (μ : Measure P) (g : P → ℝ) :=
  (∫ x, g x ^ 2 * Real.exp (1*g x) ∂μ) / (∫ x, Real.exp ((-1)*g x) ∂μ)

theorem budget_nonneg (μ : Measure P) (g : P → ℝ) : 0 ≤ cgfBudget μ g :=
  div_nonneg (integral_nonneg (fun _ => by positivity))
    (integral_nonneg (fun _ => (Real.exp_pos _).le))

omit [IsProbabilityMeasure μ] [MeasurableSpace P] in
theorem exp_under (e : ∀ x, |f x| ≤ g x) (v : |d| ≤ 1) (x : P) :
    Real.exp ((-1)*g x) ≤ Real.exp (d*f x) ∧
      Real.exp (d*f x) ≤ Real.exp (1*g x) := by
  have h : |d*f x| ≤ g x := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) v).trans (e x)
  simpa only [neg_one_mul,one_mul,Real.exp_le_exp] using abs_le.mp h

theorem cumulant_bound (a : lightLog μ f) (b : lightLog μ g)
    (e : ∀ x, |f x| ≤ g x) (v : |d| ≤ 1) :
    |deriv (deriv (cgf f μ)) d| ≤ cgfBudget μ g := by
  have j := light_interior a d
  have p := iteratedDeriv_two_cgf j
  rw [iteratedDeriv_succ,iteratedDeriv_one] at p
  have y := iteratedDeriv_two_cgf_eq_integral j
  rw [iteratedDeriv_succ,iteratedDeriv_one] at y
  have q : 0 ≤ deriv (deriv (cgf f μ)) d := by
    rw [y]
    exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (integral_exp_pos (a.2 d)).le
  rw [abs_of_nonneg q,p]
  apply (sub_le_self _ (sq_nonneg _)).trans
  have i := integral_mono (integrable_pow_mul_exp_of_mem_interior_integrableExpSet j 2)
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior b 1) 2)
    (fun x => mul_le_mul
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (e x) 2)
      (exp_under e v x).2 (Real.exp_pos _).le (sq_nonneg _))
  exact div_le_div₀ (integral_nonneg (fun _ => by positivity)) i
    (integral_exp_pos (b.2 (-1)))
    (integral_mono (b.2 (-1)) (a.2 d) (fun x => (exp_under e v x).1))

theorem moment_response_bound (a : lightLog μ f) (b : lightLog μ g)
    (e : ∀ x, |f x| ≤ g x) (v : d ∈ Set.Ioo (0:ℝ) 1) :
    |deriv (freeMoment μ f) d| ≤ cgfBudget μ g := by
  have k (r) := analyticAt_cgf (light_interior a r)
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope (cgf f μ) v.1
    (fun y _ => (k y).continuousAt.continuousWithinAt)
    (fun y _ => (k y).differentiableAt.differentiableWithinAt)
  conv_rhs at h => rw [moment_product μ f]
  simp only [zero_mul,sub_zero,mul_div_cancel_left₀ _ v.1.ne'] at h
  have u := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.Icc (0:ℝ) 1)
    (f:=deriv (cgf f μ)) (fun r _ => (k r).deriv.differentiableAt)
    (C:=cgfBudget μ g) (fun r hr => by
      rw [Real.norm_eq_abs]
      exact cumulant_bound a b e (by rw [abs_of_nonneg hr.1]; exact hr.2)) (convex_Icc ..)
    (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1.le,(ht.2.trans v.2).le⟩) ⟨v.1.le,v.2.le⟩
  rw [h,moment_first a,add_sub_cancel_left,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,
    abs_of_pos v.1,abs_of_pos (sub_pos.mpr ht.2)] at u
  apply le_of_mul_le_mul_left _ v.1
  exact u.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ ht.1.le) (budget_nonneg μ g)).trans_eq
    (mul_comm _ _))

-- REPORTS
end SK
end
end
#check SK.budget_nonneg
#print axioms SK.budget_nonneg
#check SK.exp_under
#print axioms SK.exp_under
#check SK.cumulant_bound
#print axioms SK.cumulant_bound
#check SK.moment_response_bound
#print axioms SK.moment_response_bound
