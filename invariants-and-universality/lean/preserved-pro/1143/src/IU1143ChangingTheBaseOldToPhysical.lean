module

public import IU1143ChangingTheBaseOldProduct

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

variable {B Z : Type*} [mB : MeasurableSpace B] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
local instance physicalRawMS : MeasurableSpace (OriginalRawStone B) := borel _
local instance physicalRawBorel : BorelSpace (OriginalRawStone B) := ⟨rfl⟩

variable (m : Measure B) [IsFiniteMeasure m] (A : (measurableConcreteSetAlgebra B).Event)

theorem physical_old_base_coarse_equality1143 :
    let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
    @Measure.map _ _ mB (clopenSigma (OriginalRawStone B))
      (rawStonePoint (measurableConcreteSetAlgebra B)) (m.restrict A.val) =
    @Measure.map _ _ _ (clopenSigma (OriginalRawStone B))
      (Subtype.val : OriginalEssentialStone m → OriginalRawStone B) b := by
  let R := OriginalRawStone B
  let S := OriginalEssentialStone m
  let a := m.restrict A.val
  let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
  let T := measurableConcreteSetAlgebra B
  let f : B → R := rawStonePoint T
  let g : S → R := Subtype.val
  have hf : @Measurable _ _ _ (clopenSigma R) f := oldPoint_coarse_measurable1143 B
  have hg : @Measurable _ _ _ (clopenSigma R) g :=
    measurable_generateFrom fun _ h =>
      ((show IsClopen _ from h).isOpen.preimage continuous_subtype_val).measurableSet
  let P := @Measure.map _ _ _ (clopenSigma R) f a
  let Q := @Measure.map _ _ _ (clopenSigma R) g b
  have h (C : Set R) (hC : IsClopen C) : P C = Q C := by
    obtain ⟨D,rfl⟩ := rawStoneHat_surj_clopen T hC
    let E : T.Event := ⟨D.1 ∩ A.1,T.inter_mem D.2 A.2⟩
    have hi : rawStoneHat T E = rawStoneHat T D ∩ rawStoneHat T A := by
      apply rawStone_clopen_eq_of_trace T (rawStoneHat_isClopen _ _)
        ((rawStoneHat_isClopen _ _).inter (rawStoneHat_isClopen _ _))
      simp only [preimage_inter,rawStoneHat_preimage,E]
    have hb : g ⁻¹' rawStoneHat T D ∩ (originalEssentialClopen m A : Set S) =
        (originalEssentialClopen m E : Set S) := by
      change g ⁻¹' rawStoneHat T D ∩ g ⁻¹' rawStoneHat T A = g ⁻¹' rawStoneHat T E
      rw [hi,preimage_inter]
    unfold P Q a b
    rw [Measure.map_apply hf (clopenSigma_basic hC), Measure.map_apply hg (clopenSigma_basic hC),
      Measure.restrict_apply (hf (clopenSigma_basic hC)), Measure.restrict_apply (hg (clopenSigma_basic hC)),
      hb,originalEssentialBaseLaw_hat]
    change m (rawStonePoint T ⁻¹' rawStoneHat T D ∩ A.1) = m (D.1 ∩ A.1)
    rw [rawStoneHat_preimage]
  exact ext_of_generate_finite {U : Set R | IsClopen U} rfl (clopenPi1143 R) h
    (h _ isClopen_univ)

set_option maxHeartbeats 1200000 in
/-- A principal component of the old ordinary product and its actual
Radon representative on the essential Stone support have the same
positive law cone, with exact matching of all old base cuts and TV. -/
theorem oldProductToStonePrincipal1143
    (hZ : IsTopologicalBasis {D : Set Z | IsClopen D})
    (e : @Measure Z (clopenSigma Z)) [@IsFiniteMeasure _ (clopenSigma Z) e]
    (η : @Measure Z (borel Z)) [@IsProbabilityMeasure _ (borel Z) η]
    [@Measure.Regular _ (borel Z) _ η] (hη : η.trim clopenSigma_le_borel = e) :
    let S := OriginalEssentialStone m
    letI : CompactSpace S := isCompact_iff_compactSpace.mp
      (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    let old := @Measure.prod B Z mB (clopenSigma Z) (m.restrict A.val) e
    let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
    let s := coinProduct b η
    letI : MeasurableSpace (B × Z) := mB.prod (clopenSigma Z)
    letI : MeasurableSpace (S × Z) := borel _
    ∃ F : @ActualPrincipalCone (B × Z) (mB.prod (clopenSigma Z)) old ≃
        @ActualPrincipalCone (S × Z) (borel _) s,
      (∀ (C : (measurableConcreteSetAlgebra B).Event) u,
        (F u).1 (Prod.fst ⁻¹' (originalEssentialClopen m C : Set S)) =
          u.1 (Prod.fst ⁻¹' C.1)) ∧
      (∀ u v, ((F u).1.toSignedMeasure - (F v).1.toSignedMeasure).totalVariation univ =
        (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ) := by
  let S := OriginalEssentialStone m
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp
    (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  let a := m.restrict A.val
  let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
  let _ : b.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  let s := coinProduct b η
  let T := measurableConcreteSetAlgebra B
  let R := OriginalRawStone B
  let f : B → R := rawStonePoint T
  let g : S → R := Subtype.val
  have hg : Continuous g := continuous_subtype_val
  have hgFull (U : Set S) (hU : IsClopen U) : ∃ V : Set R, IsClopen V ∧ g ⁻¹' V = U := by
    obtain ⟨D,hD⟩ := originalEssentialClopen_surjective m ⟨U,hU⟩
    exact ⟨rawStoneHat T D,rawStoneHat_isClopen T D,congrArg (fun c : Clopens S => (c : Set S)) hD⟩
  have hq' := physicalProduct_projection_separates1143
    (originalEssentialBase_clopen_basis m) hZ hg hgFull s
  have hLaw := physicalProduct_projection_law1143 hg b e η hη
  let _ : MeasurableSpace (S × Z) := borel _
  let _ : MeasurableSpace Z := clopenSigma Z
  let _ : MeasurableSpace (R × Z) := (clopenSigma R).prod (clopenSigma Z)
  let old := a.prod e
  let p := Prod.map f (id : Z → Z)
  let q := Prod.map g (id : Z → Z)
  have hf : @Measurable _ _ _ (clopenSigma R) f := oldPoint_coarse_measurable1143 B
  have hp : Measurable p := hf.prodMap measurable_id
  have hq : Measurable q := physicalProjection_measurable1143 hg
  have hcommon : old.map p = s.map q := by
    let _ : MeasurableSpace R := clopenSigma R
    have h := (Measure.map_prod_map a e hf (measurable_id : Measurable (id : Z → Z))).symm
    rw [Measure.map_id, physical_old_base_coarse_equality1143 m A] at h
    exact h.trans hLaw
  obtain ⟨F,hF,hTV⟩ := commonProjectionPrincipal1143 old s hp hq hcommon
    (oldProduct_projection_separates1143 old) hq'
  refine ⟨F,?_,hTV⟩
  intro C u
  let V := rawStoneHat T C ×ˢ (univ : Set Z)
  have hm : MeasurableSet V := (clopenSigma_basic (rawStoneHat_isClopen T C)).prod MeasurableSet.univ
  have h := congrArg (fun v : Measure (R × Z) => v V) (hF u)
  rw [Measure.map_apply hq hm, Measure.map_apply hp hm] at h
  have ep : p ⁻¹' V = Prod.fst ⁻¹' C.1 := by
    change (rawStonePoint T ⁻¹' rawStoneHat T C) ×ˢ (univ : Set Z) = _
    rw [rawStoneHat_preimage,prod_univ]
  have eq : q ⁻¹' V = Prod.fst ⁻¹' (originalEssentialClopen m C : Set S) := by
    change (originalEssentialClopen m C : Set S) ×ˢ (univ : Set Z) = _
    exact prod_univ
  rwa [eq,ep] at h

#print axioms physical_old_base_coarse_equality1143
#print axioms oldProductToStonePrincipal1143
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
