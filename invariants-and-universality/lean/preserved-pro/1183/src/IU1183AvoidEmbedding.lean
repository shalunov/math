module
public import IU1183StrongZ
public import IU1183ExtensorLift
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u
set_option maxHeartbeats 800000

/-- Refine a diagonal neighborhood to control two successive approximations.
The distance to the complement is evaluated at their common point. -/
theorem diagonal_two_steps {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ S : Set (Y × Y), (∀ y, S ∈ 𝓝 (y,y)) ∧
      ∀ x y z, (x,y) ∈ S → (y,z) ∈ S → (x,z) ∈ R := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let B := (interior R)ᶜ
  by_cases hn : B.Nonempty
  · let d (y : Y) := Metric.infDist (y,y) B
    have hd : Continuous d := (Metric.continuous_infDist_pt B).comp
      (continuous_id.prodMk continuous_id)
    have pos (y : Y) : 0 < d y := by
      apply (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hn).mp
      exact fun hy => hy (mem_interior_iff_mem_nhds.mpr (hR y))
    let S := {p : Y × Y | dist p.2 p.1 < d p.2} ∩ {p : Y × Y | dist p.1 p.2 < d p.1}
    have ho : IsOpen S :=
      (isOpen_lt (continuous_snd.dist continuous_fst) (hd.comp continuous_snd)).inter
        (isOpen_lt (continuous_fst.dist continuous_snd) (hd.comp continuous_fst))
    refine ⟨S,fun y => ho.mem_nhds ?_,?_⟩
    · have h : dist y y < d y := by rw [dist_self]; exact pos y
      exact ⟨h,h⟩
    · intro x y z h1 h2
      have h : dist (y,y) (x,z) < d y := max_lt h1.1 h2.2
      by_contra he
      have hm : (x,z) ∈ B := fun hz => he (interior_subset hz)
      exact h.not_ge (Metric.infDist_le_dist_of_mem hm)
  · exact ⟨univ,fun _ => univ_mem,fun x _ z _ _ => interior_subset
      (Classical.byContradiction fun h => hn ⟨(x,z),h⟩)⟩

/-- In the corrected enlargement argument the approximating embedding
can miss a whole closed neighborhood of a given strong Z-set. -/
theorem avoid_embedding {Y : Type u} [TopologicalSpace Y] (h : HilbertCriteria.{u} Y)
    (K : Set Y) (hk : StrongZ K) (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ a : Y → Y, ∃ N : Set Y, IsClosedEmbedding a ∧ IsClosed N ∧ K ⊆ interior N ∧
      (∀ y, (y,a y) ∈ R) ∧ Disjoint (range a) N ∧ StrongZ (range a) := by
  let : IsCompletelyMetrizableSpace Y := h.2.1
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨hu,hr,hs⟩ := HilbertCriteria.domains.{u,u} h
  obtain ⟨S,hS,step⟩ := diagonal_two_steps R hR
  obtain ⟨f,hf,hnear,avoid⟩ := hk.2 S hS
  let T := (closure (range f) ×ˢ K)ᶜ
  have ho : IsOpen T := (isClosed_closure.prod hk.1).isOpen_compl
  have hT (y : Y) : T ∈ 𝓝 (y,y) :=
    ho.mem_nhds (fun hy => disjoint_left.mp avoid hy.1 hy.2)
  obtain ⟨a,ha,he,hz⟩ := strong_approximation hu hr hs Y le_rfl f hf (S ∩ T)
    (fun y => inter_mem (hS y) (hT y))
  have hm : K ⊆ (range a)ᶜ := by
    intro z hz' ha'
    obtain ⟨y,rfl⟩ := ha'
    exact (he y).2 ⟨subset_closure (mem_range_self y),hz'⟩
  obtain ⟨W,hW,hw,hcl⟩ := normal_exists_closure_subset hk.1 ha.isClosed_range.isOpen_compl hm
  refine ⟨a,closure W,ha,isClosed_closure,?_,fun y => step _ _ _ (hnear y) (he y).1,?_,hz⟩
  · exact hw.trans (interior_maximal subset_closure hW)
  · exact disjoint_left.mpr fun _ hx hn => hcl hn hx

#print axioms diagonal_two_steps
#print axioms avoid_embedding
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
