module
public import SKProbeTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {ι : Type} [Fintype ι] (x y : ι → ℝ)

theorem joint_tests {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (l : Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ)) (hx : ∀ i, x i ∈ Icc 0 β)
    (hy : ∀ i, y i ∈ Icc 0 β) {F : (ι → ℝ) → ℝ} (hf : Continuous F) :
    Tendsto (fun k => ∫ g : Sample (N k), (∫ p, F (fun i => Q p (x i) (y i))
      ∂gibbsLoops (energy g) Γ β) ∂disorder (N k)) atTop
        (𝓝 (∫ z, F (fun i => limitQ Γ hb z (x i) (y i)) ∂(μ : Measure _))) := by
  have hl : GridLimit hg hb μ := ⟨N,hN,l⟩
  have v : IsCompact (cubeRange ι) := isCompact_Icc
  obtain ⟨C,b⟩ := v.exists_bound_of_continuousOn hf.continuousOn
  have w := Metric.uniformContinuousOn_iff.mp (v.uniformContinuousOn_of_continuous hf.continuousOn)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have p : 0 < ε/4 := by positivity
  obtain ⟨δ,hd,q⟩ := w (ε/4) p
  obtain ⟨m,hm,mm⟩ := ((off_limit x y hg hb hx hy hd).and
    (Metric.tendsto_nhds.mp (mesh_test x y hl hx hy hf b) _ p)).exists
  have m1 := (hm.comp hN).mul_const (2*C)
  rw [zero_mul] at m1
  have m2 := grid_test l (hf.comp (approx_cont x y hb m))
  filter_upwards [m1.eventually (gt_mem_nhds p),Metric.tendsto_nhds.mp m2 _ p] with k hk h
  have a := compare_probes x y hg hb (N k) m hf b p q
  have a' := a.trans_lt (add_lt_add_right hk (ε/4))
  rw [annealed_integral hg hb.le (probes_int x y hg hb (N k) hf b)] at a'
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add a' h) mm).trans_eq (by ring))

-- REPORTS
end SK
end
end
#check SK.joint_tests
#print axioms SK.joint_tests
