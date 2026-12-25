module
public import IU1183HilbertRim
public import IU1183HilbertApprox
public import IU1183BundleShrink
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000


/-- A whole closed neighborhood of a strong Z-set misses the rim after
a horizontally controlled motion fixing the lower third. -/
theorem hilbert_avoid (I : Type u) [Infinite I] (K : Set ℓ²(I,ℝ)) (hk : StrongZ K)
    (R : Set (ℓ²(I,ℝ) × ℓ²(I,ℝ))) (hR : ∀ x, R ∈ 𝓝 (x,x)) :
    let E := ℓ²(I,ℝ)
    ∃ (N : Set E) (G : (E × MetricCone E) ≃ₜ (E × MetricCone E)),
      IsClosed N ∧ K ⊆ interior N ∧ (∀ p, (p.1,(G p).1) ∈ R) ∧
      (∀ p, p.2.val.1 ≤ 1/3 → G p = p) ∧
      (∀ x t, (x,Cone.rim t) ∉ G '' (N ×ˢ univ)) := by
  obtain ⟨D,dD,step⟩ := Tube.hilbert_rim I R hR
  obtain ⟨S,hS,two⟩ := diagonal_two_steps D dD
  obtain ⟨f,hf,hnear,avoid⟩ := hk.2 S hS
  let T := (closure (range f) ×ˢ K)ᶜ
  have ho : IsOpen T := (isClosed_closure.prod hk.1).isOpen_compl
  have hT (y : ℓ²(I,ℝ)) : T ∈ 𝓝 (y,y) :=
    ho.mem_nhds (fun hy => disjoint_left.mp avoid hy.1 hy.2)
  obtain ⟨a,ha,he,_⟩ := hilbert_approx I (D := ℓ²(I,ℝ)) le_rfl f hf (S ∩ T)
    (fun y => inter_mem (hS y) (hT y))
  have hm : K ⊆ (range a)ᶜ := by
    intro z hz ha'
    obtain ⟨y,rfl⟩ := ha'
    exact (he y).2 ⟨subset_closure (mem_range_self y),hz⟩
  obtain ⟨W,hW,hw,hcl⟩ := normal_exists_closure_subset hk.1 ha.isClosed_range.isOpen_compl hm
  obtain ⟨G,eq,ctrl,fix⟩ := step a ha (fun y => two _ _ _ (hnear y) (he y).1)
  refine ⟨closure W,G,isClosed_closure,hw.trans (interior_maximal subset_closure hW),ctrl,fix,?_⟩
  rintro x t ⟨p,hp,e⟩
  obtain rfl := G.injective (e.trans (eq (x,t)).symm)
  exact hcl hp.1 (mem_range_self x)

theorem reverse_bundle {Y : Type u} [MetricSpace Y] [IsCompletelyMetrizableSpace Y] [Nonempty Y]
    (h : ControlledCollapse.{w} Y) (y₀ : Y) :
    let E := BoundaryHilbert Y
    let : Nonempty (MetricCone E) := ⟨coneVertex E⟩
    let : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
    ∀ K : Set E, StrongZ K → K.Nonempty →
      ShrinksFix (Bundle.project (Z := Y × MetricCone E) K) {p | p.2 = (y₀,coneVertex E)} := by
  let I := (metricDensity Y).ord.ToType
  let : Infinite I :=
    Cardinal.infinite_iff.mpr (h.1.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  intro E _ _ K hk hn
  exact Bundle.shrink h y₀ hk.1 hn (hilbert_avoid I K hk)

#print axioms hilbert_avoid
#print axioms reverse_bundle
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

