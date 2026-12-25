module
public import IU1183PlaceOver
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

def NearHomeo {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) : Prop :=
  Continuous f ∧ ∀ S : Set (B × B), (∀ z, S ∈ 𝓝 (z,z)) →
    ∃ e : A ≃ₜ B, ∀ a, (f a,e a) ∈ S

/-- The controlled near-homeomorphism and neighborhood basis of 2.3.
The auxiliary r records the base of every image point. -/
def ConeCollapse (Y : Type u) [TopologicalSpace Y] : Prop :=
  let E := BoundaryHilbert Y
  let A := Y × MetricCone E
  ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∃ (g : Y × E → Y) (F : A → A) (r : A → Y),
      IsClosedEmbedding g ∧ StrongZ (range g) ∧ NearHomeo F ∧ Surjective F ∧
      Continuous r ∧ (∀ p, r (F p) = p.1) ∧
      (∀ p, (p.1,(F p).1) ∈ R) ∧
      (∀ p c, F (g p,c) = upper Y E p) ∧
      F '' (range g ×ˢ univ) = range (upper Y E) ∧
      (∀ P : Set Y, F '' (P ×ˢ univ) = r ⁻¹' P) ∧
      (∀ p : Y × E, ∀ V ∈ 𝓝 (upper Y E p),
        ∃ P : Set Y, IsOpen P ∧ g p ∈ P ∧ F '' (P ×ˢ univ) ⊆ V)

open Collapse in
theorem RecognitionData.cone_collapse (h : RecognitionData.{w} Y) (m : LocalMotion Y)
    (n : PairMotion Y) : ConeCollapse Y := by
  let : IsCompletelyMetrizableSpace Y := h.1.2.1
  let := upgradeIsCompletelyMetrizable Y
  let E := BoundaryHilbert Y
  intro R hR
  obtain ⟨g,hg,hz,rc,Φ,he,control⟩ := place_over h m n R hR
  let K := range g
  let F := Φ.symm ∘ project K
  let r := pr ∘ Φ
  have sf : Surjective F := Φ.symm.surjective.comp (onto K)
  have comp (p) : r (F p) = p.1 := by
    unfold r F
    rw [Function.comp_apply,Function.comp_apply,Φ.apply_symm_apply,pr_project]
  have eq (p c) : F (g p,c) = upper Y E p := by
    apply Φ.symm_apply_eq.mpr
    rw [he]
    exact (base_pr _ (mem_range_self p)).symm
  refine ⟨g,F,r,hg,hz,⟨Φ.symm.continuous.comp (continuous_project K),?_⟩,
    sf,continuous_pr.comp Φ.continuous,comp,fun p => control (project K p),eq,?_,?_,?_⟩
  · intro S hS
    have c := Φ.symm.continuous.prodMap Φ.symm.continuous
    obtain ⟨e,ec,_⟩ := rc.2 (Prod.map Φ.symm Φ.symm ⁻¹' S)
      (fun z => c.continuousAt (hS (Φ.symm z)))
    exact ⟨e.trans Φ.symm,ec⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨y,c⟩,⟨⟨p,rfl⟩,_⟩,rfl⟩
      exact ⟨p,(eq p c).symm⟩
    · rintro _ ⟨p,rfl⟩
      exact ⟨(g p,coneVertex E),⟨mem_range_self p,mem_univ _⟩,eq p _⟩
  · intro P
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (show r (F a) ∈ P from (comp a).symm ▸ ha.1)
    intro hz
    obtain ⟨p,rfl⟩ := sf z
    have hp : r (F p) ∈ P := hz
    rw [comp] at hp
    exact ⟨p,⟨hp,mem_univ _⟩,rfl⟩
  · intro p V hV
    have nh : Φ.symm ⁻¹' V ∈ 𝓝 (base K E (g p)) := by
      rw [← he]
      exact Φ.symm.continuous.continuousAt (by rw [Φ.symm_apply_apply]; exact hV)
    obtain ⟨U,hu,hall⟩ := over _ (mem_range_self p) _ nh
    refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hu,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact hall (show project K a ∈ pr ⁻¹' U from (show a.1 ∈ U from interior_subset ha.1))

#print axioms RecognitionData.cone_collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

