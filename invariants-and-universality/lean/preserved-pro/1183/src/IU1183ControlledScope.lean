module
public import IU1183PrintedCollapse
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

def share (U : Set (Set Y)) := {p : Y × Y | ∃ V ∈ U, p.1 ∈ V ∧ p.2 ∈ V}

theorem share_diag (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ)
    (y : Y) : share U ∈ 𝓝 (y,y) := by
  obtain ⟨V,hV,hy⟩ := mem_sUnion.mp (show y ∈ ⋃₀ U by rw [hc]; exact mem_univ _)
  have hm := (ho V hV).mem_nhds hy
  exact mem_of_superset (prod_mem_nhds hm hm) (fun _ hp => ⟨V,hV,hp⟩)

theorem NearHomeo.cover {A : Type v} [TopologicalSpace A] {f : A → Y} (h : NearHomeo f)
    (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ) :
    ∃ e : A ≃ₜ Y, ∀ a, ∃ V ∈ U, f a ∈ V ∧ e a ∈ V :=
  h.2 _ (share_diag U ho hc)

/-- Controlled extension for each sufficiently close closed base embedding
a. The displacement is tested on the whole cylinder. -/
theorem ControlledCollapse.extend (h : ControlledCollapse.{w} Y)
    (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ) :
    let E := BoundaryHilbert Y
    ∃ D : Set (Y × Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : Y → Y, IsClosedEmbedding a → (∀ y, (y,a y) ∈ D) →
        ∃ G : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
          G ∘ Prod.map a Cone.rim = upper Y E ∧
          (∀ p, ∃ V ∈ U, p.1 ∈ V ∧ (G p).1 ∈ V) ∧
          ∀ p, p.2.val.1 ≤ 1/3 → G p = p := by
  obtain ⟨D,d,step⟩ := h.2.2.2.1 _ (share_diag U ho hc)
  refine ⟨D,d,fun a ha hh => ?_⟩
  obtain ⟨G,hG,ctrl,fixed⟩ := step a ha hh
  exact ⟨G,funext hG,ctrl,fixed⟩

/-- The two conclusions (iii) and (iv) on p. 251, using the corrected
strong Z condition. The basis sets are themselves open. -/
theorem ControlledCollapse.lemma_2_3 (h : ControlledCollapse.{w} Y)
    (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ) :
    let E := BoundaryHilbert Y
    let A := Y × MetricCone E
    ∃ (K : Set Y) (F : A → A), StrongZ K ∧ NearHomeo F ∧
      (∀ p, ∃ V ∈ U, p.1 ∈ V ∧ (F p).1 ∈ V) ∧
      F '' (K ×ˢ univ) = range (upper Y E) ∧
      (∀ P : Set Y, IsOpen P → IsOpen (F '' (P ×ˢ univ))) ∧
      ∀ z ∈ range (upper Y E), ∀ W ∈ 𝓝 z,
        ∃ P : Set Y, IsOpen P ∧ z ∈ F '' (P ×ˢ univ) ∧ F '' (P ×ˢ univ) ⊆ W := by
  obtain ⟨g,F,r,_,hk,hf,_,cr,_,ctrl,eq,im,inv,nh⟩ :=
    h.2.2.2.2.2 _ (share_diag U ho hc)
  refine ⟨range g,F,hk,hf,ctrl,im,fun P hp => ?_,?_⟩
  · rw [inv]
    exact hp.preimage cr
  rintro _ ⟨p,rfl⟩ W hw
  obtain ⟨P,hP,mem,sub⟩ := nh p W hw
  exact ⟨P,hP,⟨(g p,coneVertex _),⟨mem,mem_univ _⟩,eq _ _⟩,sub⟩

#check ControlledCollapse.extend
#check ControlledCollapse.lemma_2_3
#print axioms NearHomeo.cover
#print axioms ControlledCollapse.extend
#print axioms ControlledCollapse.lemma_2_3
#print axioms MapSpace.cutSwap_lipschitz
#print axioms MapSpace.proxy_cutSwap
#print axioms LocalMotion
#print axioms SwapData
#print axioms Shrinks
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

