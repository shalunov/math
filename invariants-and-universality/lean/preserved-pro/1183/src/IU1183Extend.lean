module
public import IU1183MixFace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open Set Function Topology Filter Metric
set_option maxHeartbeats 800000

/-- Local finiteness keeps the weights on a single finite simplex near each
point, so only continuity on individual finite simplices is needed. -/
private theorem continuous_partition_mix {I D Y : Type*} [MetricSpace D] [MetricSpace Y]
    (ρ : PartitionOfUnity I D) (m : (I → ℝ) → Y)
    (hm : ∀ s, ContinuousOn m (MixFace s)) :
    Continuous fun x => m (fun i => ρ i x) := by
  let w (x : D) (i : I) := ρ i x
  have hw : Continuous w := continuous_pi fun i => (ρ i).continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨s,hs⟩ := ρ.exists_finset_nhds x
  have he : ∀ᶠ z in 𝓝 x, w z ∈ MixFace s := by
    filter_upwards [hs] with z hz
    exact ⟨fun i => ρ.nonneg i z,fun i hi =>
      Classical.byContradiction fun h => hi (hz.2 (mem_support.mpr h)),hz.1⟩
  exact (hm s (w x) he.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw.tendsto x,he⟩)

/-- A metric target admitting continuous mixtures on finite simplices, with
a common bound near each target point, is an absolute extensor for metric
spaces. The covering of the complement uses balls of half the distance
to the closed set. -/
theorem metric_extend_of_mixture {Y D : Type*} [MetricSpace Y] [Nonempty Y] [MetricSpace D]
    {A : Set D} (hA : IsClosed A) (f : A → Y) (hf : Continuous f)
    (mix : (↑(Aᶜ) → Y) → (↑(Aᶜ) → ℝ) → Y)
    (hcont : ∀ v s, ContinuousOn (mix v) (MixFace s))
    (hbound : ∀ v s w, w ∈ MixFace s → ∀ y : Y, ∀ ε : ℝ, 0 ≤ ε →
      (∀ i, 0 < w i → dist (v i) y ≤ ε) → dist (mix v w) y ≤ 4 * ε) :
    ∃ g : D → Y, Continuous g ∧ ∀ a : A, g a = f a := by
  classical
  by_cases hne : A.Nonempty
  case neg => exact ⟨fun _ => Classical.arbitrary Y,continuous_const,
    fun a => (hne ⟨a,a.2⟩).elim⟩
  have hpos (i : ↑(Aᶜ)) : 0 < infDist i.val A :=
    (hA.notMem_iff_infDist_pos hne).mp i.2
  have hnear (i : ↑(Aᶜ)) : ∃ a : A, dist i.val a.val < 2 * infDist i.val A := by
    obtain ⟨a,ha,hd⟩ := (infDist_lt_iff hne).mp
      (show infDist i.val A < 2 * infDist i.val A by linarith [hpos i])
    exact ⟨⟨a,ha⟩,hd⟩
  choose q hq using hnear
  let U (i : ↑(Aᶜ)) := ball i (infDist i.val A / 2)
  have hcov : univ ⊆ ⋃ i, U i :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hpos x))⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun _ => isOpen_ball) hcov
  have hclose (x i : ↑(Aᶜ)) (hi : 0 < ρ i x) (a : A) :
      dist (q i) a ≤ 6 * dist x.val a.val := by
    have hx : x ∈ U i := hρ i (subset_closure (mem_support.mpr hi.ne'))
    have hd : dist i.val x.val < infDist i.val A / 2 := mem_ball'.mp hx
    have hia : infDist i.val A ≤ dist i.val a.val := infDist_le_dist_of_mem a.2
    rw [Subtype.dist_eq]
    refine (dist_triangle_left _ _ i.val).trans ?_
    linarith [hq i,dist_triangle i.val x.val a.val]
  let v := f ∘ q
  let w (x : ↑(Aᶜ)) (i : ↑(Aᶜ)) := ρ i x
  let g (x : D) := if hx : x ∈ A then f ⟨x,hx⟩ else mix v (w ⟨x,hx⟩)
  have hga (a : A) : g a = f a := dite_eq_left a.2
  have hgb (b : ↑(Aᶜ)) : g b = mix v (w b) := dite_eq_right b.2
  have hout : ContinuousOn g Aᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_partition_mix ρ (mix v) (hcont v)).congr fun x => (hgb x).symm
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,hga⟩
  intro x
  by_cases hx : x ∈ A
  case neg => exact hout.continuousAt (hA.isOpen_compl.mem_nhds hx)
  let a : A := ⟨x,hx⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a))
    (ε / 5) (by positivity)
  refine ⟨δ / 6,by positivity,?_⟩
  intro z hz
  change dist (g z) (g a) < ε
  rw [hga a]
  by_cases hza : z ∈ A
  · let b : A := ⟨z,hza⟩
    change dist (g b) _ < _
    rw [hga b]
    exact (hfδ (x := b) (show dist z x < δ by linarith)).trans (by linarith)
  · let b : ↑(Aᶜ) := ⟨z,hza⟩
    change dist (g b) _ < _
    rw [hgb b]
    have hw : w b ∈ MixFace (ρ.finsupport b) := by
      refine ⟨fun i => ρ.nonneg i b,?_,ρ.sum_finsupport (mem_univ b)⟩
      exact fun i hi => Classical.byContradiction fun h =>
        hi ((ρ.mem_finsupport b).mpr (mem_support.mpr h))
    refine lt_of_le_of_lt (hbound v _ _ hw (f a) (ε / 5) (by positivity) ?_) (by linarith)
    intro i hi
    have hq' : dist (q i) a ≤ 6 * dist z x := hclose b i hi a
    exact (hfδ (x := q i) (by linarith)).le

#print axioms metric_extend_of_mixture
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
