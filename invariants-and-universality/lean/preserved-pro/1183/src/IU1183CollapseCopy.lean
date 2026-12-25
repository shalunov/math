module
public import IU1183CollapseRetained
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1200000
universe u v w

theorem StrongZ.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (h : StrongZ A) (e : X ≃ₜ Y) : StrongZ (e '' A) := by
  refine ⟨e.isClosedMap _ h.1,fun R hR => ?_⟩
  let S := (fun p : X × X => (e p.1,e p.2)) ⁻¹' R
  have hs (x : X) : S ∈ 𝓝 (x,x) :=
    ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)).continuousAt
      (hR (e x))
  obtain ⟨f,hf,he,hd⟩ := h.2 S hs
  refine ⟨e ∘ f ∘ e.symm, e.continuous.comp (hf.comp e.symm.continuous), ?_, ?_⟩
  · intro y
    have h : (e (e.symm y),e (f (e.symm y))) ∈ R := he _
    rwa [e.apply_symm_apply] at h
  · rw [range_comp,range_comp,e.symm.surjective.range_eq,image_univ,← e.image_closure]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    exact disjoint_left.mp hd hx (e.injective heq ▸ hy)

theorem StrongZ.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Z → X} (h : StrongZ (range f)) (e : X ≃ₜ Y) : StrongZ (range (e ∘ f)) := by
  rw [range_comp]
  exact h.image e

namespace Collapse
variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] {K : Set Y}

theorem base_closed (K : Set Y) (E : Type v) [NormedAddCommGroup E] :
    IsClosedEmbedding (base K E) :=
  (show LeftInverse pr (base K E) from pr_base K E).isClosedEmbedding
    continuous_pr (continuous_base K E)

theorem base_pr (z : Space K E) (hz : pr z ∈ K) : base K E (pr z) = z := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change (0,0) = z.val.2.val
  symm
  apply dist_eq_zero.mp
  rw [Cone.vertex_dist]
  refine le_antisymm (z.2.trans ?_) z.val.2.2.1.1
  exact (min_le_right _ _).trans_eq (infDist_zero_of_mem hz)

theorem base_range {A : Type w} (g : A → Y) (E : Type v) [NormedAddCommGroup E] :
    range (base (range g) E ∘ g) = pr ⁻¹' range g := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact mem_range_self a
  intro hz
  obtain ⟨a,ha⟩ := (show pr z ∈ range g from hz)
  exact ⟨a,(congrArg (base (range g) E) ha).trans (base_pr z hz)⟩

theorem base_strong {A : Type w} [TopologicalSpace A] [NormedSpace ℝ E]
    (hx : MetricExtensor.{u} Y) {g : A → Y} (hg : IsClosedEmbedding g)
    (hz : StrongZ (range g)) :
    IsClosedEmbedding (base (range g) E ∘ g) ∧ StrongZ (range (base (range g) E ∘ g)) := by
  refine ⟨(base_closed _ _).comp hg,?_⟩
  rw [base_range]
  exact retained hx hz

#print axioms StrongZ.image
#print axioms StrongZ.comp
#print axioms base_closed
#print axioms base_pr
#print axioms base_range
#print axioms base_strong
end Collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
