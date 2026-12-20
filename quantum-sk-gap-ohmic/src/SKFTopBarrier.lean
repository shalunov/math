module
public import SKFCurvatureCap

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


variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem clock_complement (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (η : ℝ → ProbabilityMeasure ℝ) (t : ℝ) :
    let f := backwardHeat Γ β X α
    clockRate β f η t ≤ β^2 * (1 - momentAt f η t) := by
  intro f
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have a := backward_cap (α:=α) hg hb X t
  have b := square_tame (backward_smooth hg hb X α t)
  have c : Tame (fun x => deriv (deriv (f t)) x ^ 2) :=
    tame_sq ⟨measurable_deriv _,1,backward_curvature hg hb X _ _⟩
  apply le_sub_iff_add_le.mpr
  rw [momentAt,← integral_add (tame_int c) (tame_int b)]
  have v (x : ℝ) : deriv (deriv (f t)) x ^ 2 + deriv (f t) x ^ 2 ≤ 1 := by
    obtain ⟨m,n⟩ := a x
    have u := (abs_le.mp (backward_curvature hg hb X α t x)).2
    unfold f
    nlinarith
  simpa only [Pi.add_apply,integral_const,probReal_univ,one_smul] using
    integral_mono (μ:=(η t).toMeasure) ((tame_int c).add (tame_int b))
      (integrable_const 1) v

theorem forward_complement (a : actualForward hg hb X α η)
    (p : AdmissibleTop hb D α z) (h : t ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-(β^2*t)) ≤ 1 - momentAt (backwardHeat Γ β X α) η t := by
  have H := actual_heat_flow a p
  let S := momentAt (backwardHeat Γ β X α) η
  let U := fun x => Real.exp (β^2*x) * (1 - S x)
  have c : Continuous S := H.regular
  have d (x : ℝ) (v : x ∈ interior (Set.Icc (0:ℝ) 1)) :
      HasDerivAt U (Real.exp (β^2*x) * β^2 * (1-S x) + Real.exp (β^2*x) *
        (-clockRate β (backwardHeat Γ β X α) η x)) x := by
    have k := (moment_clock H (interior_subset v)).hasDerivAt (mem_interior_iff_mem_nhds.mp v)
    simpa only [mul_one,Pi.mul_def,U,S] using (((hasDerivAt_id' x).const_mul (β^2)).exp.mul (k.const_sub 1))
  have j : MonotoneOn U (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (show Continuous U by unfold U;fun_prop).continuousOn
      (fun x v => (d x v).differentiableAt.differentiableWithinAt)
    intro x v
    rw [(d x v).deriv]
    have e : clockRate β (backwardHeat Γ β X α) η x ≤ β^2*(1-S x) :=
      clock_complement hg hb X α η x
    linarith [mul_le_mul_of_nonneg_left e (Real.exp_pos (β^2*x)).le]
  have l := j ⟨le_rfl,zero_le_one⟩ h h.1
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm (1 - _)]
  simpa only [U,S,mul_zero,Real.exp_zero,moment_start H,sub_zero,one_mul] using l

theorem selected_top_margin (a : actualForward hg hb X α η)
    (p : AdmissibleTop hb D α z)
    (l : continuumPrice Γ β X α ≤ physicalF Γ β X) :
    Real.exp (-(β^2*z.val)) ≤ 1 - z.val ∧ Real.exp (-(β^2)) < 1 - z.val := by
  have b := support_top p
  obtain ⟨m,n⟩ := moment_contact hg hb p (actual_heat_flow a p) (forward_minimizer a p l) _ b
  have e := forward_complement a p (support_unit p b)
  rw [n] at e
  exact ⟨e,(Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_of_lt_one_right (by positivity) m))).trans_le e⟩
-- REPORTS
end SK
end
end
#check SK.clock_complement
#print axioms SK.clock_complement
#check SK.forward_complement
#print axioms SK.forward_complement
#check SK.selected_top_margin
#print axioms SK.selected_top_margin
