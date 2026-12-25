module
public import IU1183HilbertDensity
public import IU1183ProductProperties
public import IU1183Extend
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

open TopologicalSpace

/-- Real barycentric mixtures on each finite face give the extension
operator needed for the Hilbert coordinate. -/
theorem hilbert_extensor (I : Type u) : MetricExtensor.{v} ℓ²(I,ℝ) := by
  intro D _ A hA f hf
  let J := (↑(Aᶜ) : Type v)
  let mix (v : J → ℓ²(I,ℝ)) (w : J → ℝ) := ∑' i, w i • v i
  have hm (v : J → ℓ²(I,ℝ)) (s : Finset J) (w : J → ℝ) (hw : w ∈ MixFace s) :
      mix v w = ∑ i ∈ s, w i • v i := by
    apply tsum_eq_sum
    intro i hi
    rw [hw.2.1 i hi,zero_smul]
  refine metric_extend_of_mixture hA f hf mix ?_ ?_
  · intro v s
    have hc : Continuous (fun w : J → ℝ => ∑ i ∈ s, w i • v i) :=
      continuous_finsetSum s fun i _ => (continuous_apply i).smul continuous_const
    exact hc.continuousOn.congr fun w hw => hm v s w hw
  intro v s w hw y ε hε he
  have eq : mix v w - y = ∑ i ∈ s, w i • (v i - y) := by
    simp only [hm v s w hw,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      hw.2.2,one_smul]
    rfl
  rw [dist_eq_norm,eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ s, ‖w i • (v i - y)‖ ≤ ∑ i ∈ s, w i * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw.1 i)]
      rcases (hw.1 i).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact he i h) h.le
    _ = ε := by rw [← Finset.sum_mul,hw.2.2,one_mul]
    _ ≤ 4 * ε := by linarith

/-- Extend a Hilbert coordinate from a closed embedded copy. -/
theorem hilbert_extend {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace Y] {I : Type u} {g : X → Y} (hg : IsClosedEmbedding g)
    (f : X → ℓ²(I,ℝ)) (hf : Continuous f) :
    ∃ r : Y → ℓ²(I,ℝ), Continuous r ∧ ∀ x, r (g x) = f x := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let q (z : range g) : X := z.2.choose
  have he (z : range g) : g (q z) = z.val := z.2.choose_spec
  have hq : Continuous q := by
    rw [hg.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun z => (he z).symm
  obtain ⟨r,hr,e⟩ := hilbert_extensor I hg.isClosed_range (f ∘ q) (hf.comp hq)
  refine ⟨r,hr,?_⟩
  intro x
  let z : range g := ⟨g x,mem_range_self x⟩
  exact (e z).trans (congrArg f (hg.isEmbedding.injective (he z)))

#print axioms hilbert_extensor
#print axioms hilbert_extend
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

