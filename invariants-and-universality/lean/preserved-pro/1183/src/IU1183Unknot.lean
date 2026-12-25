module
public import IU1183CollarAction
public import IU1183Sphere
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

/-- Controlled ambient straightening of the exact upper-face embeddings.
The fine relation D is chosen before the closed embedding. -/
def RimControl (Y : Type u) [TopologicalSpace Y] : Prop :=
  let E := BoundaryHilbert Y
  ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∃ D : Set (Y × Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : Y → Y, IsClosedEmbedding a → (∀ y, (y,a y) ∈ D) →
      ∃ G : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
        (∀ p : Y × E, G (Prod.map a Cone.rim p) = upper Y E p) ∧
        (∀ p, (p.1,(G p).1) ∈ R) ∧ ∀ p : Y × MetricCone E, p.2.val.1 ≤ 1/3 → G p = p

theorem RecognitionData.unknot (h : RecognitionData.{w} Y) (m : LocalMotion Y) :
    RimControl Y := by
  let I := (metricDensity Y).ord.ToType
  let : Infinite I := Cardinal.infinite_iff.mpr
    (h.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨σ⟩ := sphere_homeo I
  obtain ⟨b,hb,hu⟩ := h.unit_code σ
  obtain ⟨L,hl,hd⟩ := Tube.collar_split I σ
  intro R hR
  obtain ⟨D,hD,s⟩ := Tube.zero_section m (HilbertCriteria.domains.{w,u} h.1).2.2 b hb hu R hR
  refine ⟨D,hD,fun a ha hh => ?_⟩
  obtain ⟨T,ht,hc,hf⟩ := s a ha hh
  exact Tube.collar_action L hl hd a R hR T ht hc hf

theorem RecognitionData.controlled_avoidance (h : RecognitionData.{w} Y) (m : LocalMotion Y)
    (K : Set Y) (hk : StrongZ K) (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    let E := BoundaryHilbert Y
    ∃ (a : Y → Y) (N : Set Y) (G : (Y × MetricCone E) ≃ₜ (Y × MetricCone E)),
      IsClosedEmbedding a ∧ StrongZ (range a) ∧ IsClosed N ∧ K ⊆ interior N ∧
      Disjoint (range a) N ∧ (∀ y, (y,a y) ∈ R) ∧
      IsClosedEmbedding (Prod.map a (Cone.rim (E := E))) ∧
      StrongZ (range (Prod.map a (Cone.rim (E := E)))) ∧
      (∀ p : Y × E, G (Prod.map a Cone.rim p) = upper Y E p) ∧
      (∀ p, (p.1,(G p).1) ∈ R) ∧ (∀ p, p.2.val.1 ≤ 1/3 → G p = p) ∧
      (∀ y t, (y,Cone.rim t) ∉ G '' (N ×ˢ univ)) := by
  have hy := h.1
  let : IsCompletelyMetrizableSpace Y := hy.2.1
  have c : HilbertCriteria.{u} Y := ⟨hy.1,hy.2.1,hy.2.2.1,
    (HilbertCriteria.domains.{w,u} hy).2.2,hy.2.2.2.2⟩
  obtain ⟨D,hD,s⟩ := h.unknot m R hR
  obtain ⟨a,N,ha,hn,hi,hc,hd,hz⟩ := avoid_embedding c K hk (D ∩ R)
    (fun y => inter_mem (hD y) (hR y))
  obtain ⟨G,he,hg,hf⟩ := s a ha (fun y => (hc y).1)
  obtain ⟨hv,hvz⟩ := upper_strong (E := BoundaryHilbert Y) ha
  refine ⟨a,N,G,ha,hz,hn,hi,hd,fun y => (hc y).2,hv,hvz,he,hg,hf,?_⟩
  rintro y t ⟨p,hp,eq⟩
  obtain rfl := G.injective (eq.trans (he (y,t)).symm)
  exact disjoint_left.mp hd (mem_range_self y) hp.1

#print axioms RecognitionData.unknot
#print axioms RecognitionData.controlled_avoidance
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

