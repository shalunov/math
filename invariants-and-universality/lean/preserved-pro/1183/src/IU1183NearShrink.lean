module
public import IU1183ConeCollapse
@[expose] public section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v

/-- The same control on preimages of neighborhoods as in `Shrinks`,
witnessed first by maps approximable by homeomorphisms. -/
def NearShrinks {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (p : A → B) : Prop :=
  ∀ R : Set (A × A), (∀ a, R ∈ 𝓝 (a,a)) →
  ∀ S : Set (B × B), (∀ b, S ∈ 𝓝 (b,b)) →
  ∃ f : A → A, NearHomeo f ∧ (∀ a, (p a,p (f a)) ∈ S) ∧
    ∀ b, ∃ V ∈ 𝓝 b, ∀ x y, p x ∈ V → p y ∈ V → (f x,f y) ∈ R

/-- A single approximation suffices for every neighborhood in the
shrinking condition. Both directions of the source error are controlled
even when the specified diagonal neighborhoods are asymmetric. -/
theorem NearShrinks.shrinks {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [MetrizableSpace A] [MetrizableSpace B] {p : A → B} (h : NearShrinks p) (hp : Continuous p) :
    Shrinks p := by
  intro R hR S hS
  obtain ⟨V,hV,v⟩ := diagonal_two_steps R hR
  obtain ⟨K,hK,k⟩ := diagonal_two_steps V hV
  obtain ⟨T,hT,t⟩ := diagonal_two_steps S hS
  obtain ⟨f,hf,c,s⟩ := h K hK T hT
  obtain ⟨e,ec⟩ := hf.2 ((Prod.swap ⁻¹' K) ∩ V ∩ (Prod.map p p ⁻¹' T)) (fun a =>
    inter_mem (inter_mem (continuous_swap.continuousAt (hK a)) (hV a))
      ((hp.prodMap hp).continuousAt (hT (p a))))
  refine ⟨e,fun a => t _ _ _ (c a) (ec a).2,fun b => ?_⟩
  obtain ⟨U,hU,small⟩ := s b
  refine ⟨U,hU,fun x y hx hy => ?_⟩
  exact v (e x) (f y) (e y) (k (e x) (f x) (f y) (ec x).1.1 (small x y hx hy)) (ec y).1.2

theorem NearHomeo.post {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} (hf : NearHomeo f) (L : B ≃ₜ C) :
    NearHomeo (L ∘ f) := by
  refine ⟨L.continuous.comp hf.1,fun S hS => ?_⟩
  obtain ⟨e,he⟩ := hf.2 (Prod.map L L ⁻¹' S) (fun b =>
    (L.continuous.prodMap L.continuous).continuousAt (hS (L b)))
  exact ⟨e.trans L,he⟩

#check NearShrinks
#check NearShrinks.shrinks
#check NearHomeo.post
#print axioms NearShrinks.shrinks
#print axioms NearHomeo.post
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
