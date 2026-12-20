module
public import SKJointProbes

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {ι : Type} [Fintype ι] (x y : ι → ℝ)

def cubeRange (ι : Type) := Set.Icc (fun _ : ι => (-1:ℝ)) (fun _ => 1)

omit [Fintype ι] in
theorem probes_cap (p : History n) : probes x y p ∈ cubeRange ι :=
  ⟨fun i => (abs_le.mp (Q_cap p (x i) (y i))).1,
    fun i => (abs_le.mp (Q_cap p (x i) (y i))).2⟩

omit [Fintype ι] in
theorem approx_cap (hb : 0 < β) (m : ℕ) (z : GridSpace β) :
    approxProbes x y hb m z ∈ cubeRange ι :=
  ⟨fun i => (z (lowerTick hb m (x i),lowerTick hb m (y i))).property.1,
    fun i => (z (lowerTick hb m (x i),lowerTick hb m (y i))).property.2⟩

variable {F : (ι → ℝ) → ℝ} {C : ℝ}

theorem probes_int (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (hf : Continuous F)
    (b : ∀ p ∈ cubeRange ι, ‖F p‖ ≤ C) :
    Integrable (fun p => F (probes x y p)) (annealed n Γ β) := by
  have := annealed_prob hg hb.le n
  exact (integrable_const C).mono' (hf.measurable.comp
    (probes_meas x y n)).aestronglyMeasurable
    (Eventually.of_forall fun p => b _ (probes_cap x y p))

theorem compare_probes (hg : 0 ≤ Γ) (hb : 0 < β) (n m : ℕ) (hf : Continuous F)
    (b : ∀ p ∈ cubeRange ι, ‖F p‖ ≤ C) {δ ε : ℝ} (he : 0 < ε)
    (w : ∀ p ∈ cubeRange ι, ∀ q ∈ cubeRange ι, dist p q < δ → dist (F p) (F q) < ε) :
    dist (∫ p, F (probes x y p) ∂annealed n Γ β)
      (∫ p, F (approxProbes x y hb m (observeGrid β p)) ∂annealed n Γ β) ≤
        ε + (annealed n Γ β).real (offGrid x y hb n m δ) * (2*C) := by
  have := annealed_prob hg hb.le n
  have l := probes_int x y hg hb n hf b
  have r := grid_int hg hb n (hf.comp (approx_cont x y hb m))
  simp only [Function.comp_apply] at r
  have o := off_meas x y hb n m δ
  rw [dist_eq_norm,← integral_sub l r]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (l.sub r).norm
    ((integrable_const ε).add ((integrable_const (2*C)).indicator o)) ?_).trans_eq ?_)
  · intro p
    have a := probes_cap x y p
    have d := approx_cap x y hb m (observeGrid β p)
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases k : p ∈ offGrid x y hb n m δ
    · rw [Set.indicator_of_mem k]
      exact (norm_sub_le ..).trans ((add_le_add (b _ a) (b _ d)).trans (by linarith))
    rw [Set.indicator_of_notMem k,add_zero,← dist_eq_norm]
    exact (w _ a _ d (lt_of_not_ge k)).le
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator o),
    integral_indicator_const _ o]
  simp

omit [Fintype ι] in
theorem mesh_test (hl : GridLimit hg hb μ) (hx : ∀ i, x i ∈ Icc 0 β)
    (hy : ∀ i, y i ∈ Icc 0 β) (hf : Continuous F)
    (b : ∀ p ∈ cubeRange ι, ‖F p‖ ≤ C) :
    Tendsto (fun m => ∫ z, F (approxProbes x y hb m z) ∂(μ : Measure _)) atTop
      (𝓝 (∫ z, F (fun i => limitQ Γ hb z (x i) (y i)) ∂(μ : Measure _))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun m => (hf.comp (approx_cont x y hb m)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall fun z => b _ (approx_cap x y hb m z)) ?_
  filter_upwards [grid_good hl] with z hz
  apply hf.continuousAt.tendsto.comp
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [approxProbes,realized hg hz]
  exact (profile_cont hg hb z).continuousAt.tendsto.comp
    ((lower_tendsto hb (hx i)).sub (lower_tendsto hb (hy i))).abs

-- REPORTS
end SK
end
end
#check SK.probes_cap
#print axioms SK.probes_cap
#check SK.approx_cap
#print axioms SK.approx_cap
#check SK.probes_int
#print axioms SK.probes_int
#check SK.compare_probes
#print axioms SK.compare_probes
#check SK.mesh_test
#print axioms SK.mesh_test
