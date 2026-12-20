module
public import SKArrayGG
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [T2Space Z]
    {μ ν : Measure (Z × ↥Band)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem compact_int {P : Type} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ] {f : P → ℝ} (u : Continuous f) :
    Integrable f μ := by
  obtain ⟨c,l⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuousOn
  exact Integrable.of_bound u.aestronglyMeasurable c (Eventually.of_forall fun p => l p trivial)

omit [SecondCountableTopology Z] [T2Space Z] in
theorem mixed_monomials {F : Z → ℝ} (h : Continuous F)
    (r : ∀ k : ℕ, (∫ z, F z.1 * z.2.val ^ k ∂μ) = ∫ z, F z.1 * z.2.val ^ k ∂ν)
    (p : Polynomial ℝ) :
    (∫ z, F z.1 * p.eval z.2.val ∂μ) = ∫ z, F z.1 * p.eval z.2.val ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [Polynomial.eval_add,mul_add]
    have i (w : Measure (Z × ↥Band)) [IsFiniteMeasure w] (l : Polynomial ℝ) :
        Integrable (fun z => F z.1 * l.eval z.2.val) w :=
      compact_int w ((h.comp continuous_fst).mul (l.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    rw [integral_add (i μ p) (i μ q),integral_add (i ν p) (i ν q),a,b]
  | monomial k a =>
    simp only [Polynomial.eval_monomial,mul_left_comm (F _) a]
    rw [integral_const_mul,integral_const_mul,r]

omit [SecondCountableTopology Z] [T2Space Z] in
theorem mixed_continuous {F : Z → ℝ} (h : Continuous F)
    (r : ∀ k : ℕ, (∫ z, F z.1 * z.2.val ^ k ∂μ) = ∫ z, F z.1 * z.2.val ^ k ∂ν)
    (g : C(↥Band,ℝ)) :
    (∫ z, F z.1 * g z.2 ∂μ) = ∫ z, F z.1 * g z.2 ∂ν := by
  have c (w : Measure (Z × ↥Band)) [IsFiniteMeasure w] :
      Continuous (fun f : C(↥Band,ℝ) => ∫ z, F z.1 * f z.2 ∂w) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    let V := fun (l : C(↥Band,ℝ)) (z : Z × ↥Band) => F z.1 * l z.2
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖F z.1‖ * (‖f‖+1)) (Eventually.of_forall fun l =>
        (show Continuous (V l) by unfold V;fun_prop).aestronglyMeasurable) ?_
      (compact_int w (by fun_prop)) ?_
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖f‖ < ‖f‖+1 by linarith))] with l a
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((l.norm_coe_le_norm z.2).trans a.le) (norm_nonneg _)
    filter_upwards with z
    exact (show Continuous (fun l : C(↥Band,ℝ) => F z.1 * l z.2) by fun_prop).continuousAt
  refine closure_minimal ?_ (isClosed_eq (c μ) (c ν)) (continuousMap_mem_polynomialFunctions_closure _ _ g)
  rintro f ⟨p,_,rfl⟩
  exact mixed_monomials h r p


theorem mixed_ext (r : ∀ (F : Z → ℝ), Continuous F → (∀ x, |F x| ≤ 1) →
    ∀ k : ℕ, (∫ z, F z.1 * z.2.val ^ k ∂μ) = ∫ z, F z.1 * z.2.val ^ k ∂ν) :
    μ = ν := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  apply mixed_continuous f.continuous _ (⟨g,g.continuous⟩ : C(↥Band,ℝ))
  intro k
  let c := ‖f‖ + 1
  have y : 0 < c := by unfold c;positivity
  have l := r (fun x => f x / c) (f.continuous.div_const _) (by
    intro x
    rw [abs_div,abs_of_pos y,div_le_iff₀ y,one_mul,← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans (by unfold c;linarith)) k
  simp only [div_mul_eq_mul_div,integral_div] at l
  exact (div_left_inj' y.ne').mp l

-- REPORTS
end SK
end
end
#check SK.compact_int
#print axioms SK.compact_int
#check SK.mixed_monomials
#print axioms SK.mixed_monomials
#check SK.mixed_ext
#print axioms SK.mixed_ext
#check SK.mixed_continuous
#print axioms SK.mixed_continuous
