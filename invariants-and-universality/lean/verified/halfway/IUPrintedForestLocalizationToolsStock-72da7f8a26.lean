import IUCategoryNamedStabilizerCantorStock
import IUCategoryProjectionPreservingAbsorptionStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem nonmeager_bp_local_rectangle {Z : Type u} {X : Type v}
    [TopologicalSpace Z] [TopologicalSpace X]
    (D : Set (Z×X)) (hBP : BaireMeasurableSet D) (hD : ¬IsMeagre D) :
    ∃ (W : Set Z) (O : Set X), IsOpen W ∧ W.Nonempty ∧ IsOpen O ∧ O.Nonempty ∧
      {q : W×X | q.2∈O → (q.1.1,q.2)∈D}∈residual (W×X) := by
  obtain ⟨U,hU,hEq⟩ := hBP.residualEq_isOpen
  have hu : U.Nonempty := by
    by_contra h
    have e : U=∅ := Set.not_nonempty_iff_eq_empty.mp h
    subst U
    apply hD
    change Dᶜ∈residual _
    exact (eventuallyEqSet_iff.mp hEq).mono fun _ hx ha=>hx.mp ha
  obtain ⟨⟨z,x⟩,hx⟩ := hu
  obtain ⟨W,O,hW,hO,hz,hxO,hWO⟩ := isOpen_prod_iff.mp hU z x hx
  let f : W×X→Z×X := Prod.map Subtype.val id
  have hf : Continuous f := continuous_subtype_val.prodMap continuous_id
  have hof : IsOpenMap f := hW.isOpenMap_subtype_val.prodMap IsOpenMap.id
  have H := (tendsto_residual_of_isOpenMap hf hof).eventually (eventuallyEqSet_iff.mp hEq)
  refine ⟨W,O,hW,⟨z,hz⟩,hO,⟨x,hxO⟩,?_⟩
  exact H.mono fun q h hO=> h.mpr (hWO ⟨q.1.2,hO⟩)

theorem isGdelta_nested_image {Z : Type u} [TopologicalSpace Z] {B : Set Z} (hB : IsGδ B)
    {A : Set B} (hA : IsGδ A) : IsGδ ((Subtype.val : B→Z) '' A) := by
  obtain ⟨W,hW,hE⟩ := hA.eq_iInter_nat
  choose U hU hEq using fun i=>(IsInducing.subtypeVal.isOpen_iff.mp (hW i))
  have e : ((Subtype.val : B→Z) '' A) = B ∩ ⋂ i,U i := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      refine ⟨b.2,mem_iInter.mpr fun i=>?_⟩
      have hz := mem_iInter.mp (hE ▸ hb) i
      change b∈(Subtype.val : B→Z) ⁻¹' U i
      rw [hEq i]
      exact hz
    · rintro ⟨hBz,hUz⟩
      refine ⟨⟨z,hBz⟩,?_,rfl⟩
      rw [hE]
      refine mem_iInter.mpr fun i=>?_ 
      rw [←hEq i]
      exact mem_iInter.mp hUz i
  rw [e]
  exact hB.inter (IsGδ.iInter_of_isOpen hU)

def nestedImageHomeomorph {Z : Type u} [TopologicalSpace Z] {B : Set Z} (A : Set B) :
    A≃ₜ ((Subtype.val : B→Z) '' A) where
  toFun x := ⟨x.1.1,x.1,x.2,rfl⟩
  invFun x :=
    let b : B := ⟨x.1,(Classical.choose x.2).2 |> fun h=> (Classical.choose_spec x.2).2 ▸ h⟩
    ⟨b,by
      have eq : b=Classical.choose x.2 := Subtype.ext (Classical.choose_spec x.2).2.symm
      exact eq.symm ▸ (Classical.choose_spec x.2).1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem dense_nested_image {Z : Type u} [TopologicalSpace Z] {B : Set Z} (hB : Dense B)
    {A : Set B} (hA : Dense A) : Dense ((Subtype.val : B→Z) '' A) := by
  have h := hB.denseRange_val.comp hA.denseRange_val continuous_subtype_val
  have e : range (fun x : A=>x.1.1) = ((Subtype.val : B→Z) '' A) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.1,p.2,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  exact e ▸ h

theorem forest_discrete_continuous_of_local {Z : Type w} [TopologicalSpace Z] {A : Type v} (j : Z→A)
    (h : ∀ z,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ z'∈V,j z'=j z) :
    @Continuous Z A inferInstance ⊥ j := by
  apply continuous_def.mpr
  intro U _
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,hV,hzV,hj⟩ := h z
  exact Filter.mem_of_superset (hV.mem_nhds hzV) (fun y hy=>by
    change j y∈U
    rw [hj y hy]
    exact hz)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.nonmeager_bp_local_rectangle
#print axioms InvariantsUniversality.Chapter4.Interval.isGdelta_nested_image
#print axioms InvariantsUniversality.Chapter4.Interval.nestedImageHomeomorph
