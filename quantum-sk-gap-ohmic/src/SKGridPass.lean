module
public import SKGridLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem limit_zero_open (hl : GridLimit hg hb μ) (s : Set (GridSpace β)) (ho : IsOpen s)
    (ht : Tendsto (fun n => (annealed n Γ β).real (observeGrid β ⁻¹' s)) atTop (𝓝 0)) :
    (μ : Measure _) s = 0 := by
  obtain ⟨N,hN,hT⟩ := hl.subsequence
  have a : Tendsto (fun k => (gridLaw hg hb (N k) : Measure _) s) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal (ht.comp hN)
    rw [ENNReal.ofReal_zero] at t
    refine t.congr' (Eventually.of_forall fun k => ?_)
    have := annealed_prob hg hb.le (N k)
    dsimp only [Function.comp_apply]
    rw [grid_push hg hb _ ho.measurableSet]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT ho).trans_eq a.liminf_eq)

theorem grid_closed (hl : GridLimit hg hb μ) {P : GridSpace β → Prop}
    (hc : IsClosed {z | P z})
    (h : ∀ n : ℕ, 0 < n → ∀ d : Cube n → ℝ, ∀ᵐ p ∂gibbsLoops d Γ β, P (observeGrid β p)) :
    ∀ᵐ z ∂(μ : Measure _), P z := by
  rw [ae_iff]
  apply limit_zero_open hl _ hc.isOpen_compl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e := annealed_ae hg hb.le (P := fun p : History n => P (observeGrid β p))
    (observe_grid_meas _ _ hc.measurableSet) (h n hn)
  exact ENNReal.toReal_zero.symm.trans (congrArg ENNReal.toReal (ae_iff.mp e)).symm

theorem grid_test {N : ℕ → ℕ} (hT : Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ))
    {f : GridSpace β → ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ p, f (observeGrid β p) ∂annealed (N k) Γ β) atTop
      (𝓝 (∫ z, f z ∂(μ : Measure _))) := by
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hT
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
  simp_rw [← grid_integral hg hb _ hf]
  exact t

theorem grid_int (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ)
    {f : GridSpace β → ℝ} (hf : Continuous f) :
    Integrable (fun p => f (observeGrid β p)) (annealed n Γ β) := by
  have i : Integrable f (gridLaw hg hb n : Measure _) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [gridLaw,ProbabilityMeasure.toMeasure_map] at i
  exact i.comp_measurable (observe_grid_meas _ _)

-- REPORTS
end SK
end
end
#check SK.limit_zero_open
#print axioms SK.limit_zero_open
#check SK.grid_closed
#print axioms SK.grid_closed
#check SK.grid_test
#print axioms SK.grid_test
#check SK.grid_int
#print axioms SK.grid_int
