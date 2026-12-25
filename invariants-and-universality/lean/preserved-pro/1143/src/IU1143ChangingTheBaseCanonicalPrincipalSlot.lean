module

public import IU1143ChangingTheBaseOldToPhysical
public import IU1143ChangingTheBaseCoinRadon
public import IU1143ChangingTheBaseCoinTopology
public import OriginalFibreMaharamRecovered

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section
universe u

variable {B : Type*} [mB : MeasurableSpace B]
local instance canonicalRawMS : MeasurableSpace (OriginalRawStone B) := borel _
local instance canonicalRawBorel : BorelSpace (OriginalRawStone B) := ⟨rfl⟩
variable (m : Measure B) [IsFiniteMeasure m] (A : (measurableConcreteSetAlgebra B).Event)

theorem actualCompactPrincipalSlotPhysical1143
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (hZ : IsTopologicalBasis {D : Set Z | IsClopen D})
    {z0 : MeasurableSpace Z} (h : z0 = clopenSigma Z)
    (e : @Measure Z z0) [@IsProbabilityMeasure _ z0 e] :
    ∃ η : @Measure Z (borel Z),
    ∃ hp : @IsProbabilityMeasure _ (borel Z) η,
    @Measure.Regular _ (borel Z) _ η ∧
    η.trim clopenSigma_le_borel = (h ▸ e : @Measure Z (clopenSigma Z)) ∧
    let S := OriginalEssentialStone m
    letI : CompactSpace S := isCompact_iff_compactSpace.mp
      (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    letI : IsProbabilityMeasure η := hp
    let old := @Measure.prod B Z mB z0 (m.restrict A.val) e
    let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
    let s := coinProduct b η
    letI : MeasurableSpace (B × Z) := mB.prod z0
    letI : MeasurableSpace (S × Z) := borel _
    ∃ F : @ActualPrincipalCone (B × Z) (mB.prod z0) old ≃
        @ActualPrincipalCone (S × Z) (borel _) s,
      (∀ (C : (measurableConcreteSetAlgebra B).Event) u,
        (F u).1 (Prod.fst ⁻¹' (originalEssentialClopen m C : Set S)) =
          u.1 (Prod.fst ⁻¹' C.1)) ∧
      (∀ u v, ((F u).1.toSignedMeasure - (F v).1.toSignedMeasure).totalVariation univ =
        (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ) := by
  subst z0
  obtain ⟨η,hp,hr,he⟩ := coinRadonRepresentative1143 hZ e
  let _ : @IsProbabilityMeasure _ (borel Z) η := hp
  let _ : @Measure.Regular _ (borel Z) _ η := hr
  exact ⟨η,hp,hr,he,oldProductToStonePrincipal1143 m A hZ e η he⟩

#print axioms actualCompactPrincipalSlotPhysical1143

/-- A canonical old slot is represented by the same coin law on the full
Borel space. All old marks and the variation of every signed difference
are preserved on the entire principal positive cone. -/
theorem actualCanonicalPrincipalSlotPhysical (t : RelativeFibreShape.{u})
    (e : Measure t.Fibre) [IsProbabilityMeasure e] :
    let Z := t.Fibre
    let z0 := relativeFibreMeasurable t
    ∃ η : @Measure Z (borel Z),
    ∃ hp : @IsProbabilityMeasure _ (borel Z) η,
    @Measure.Regular _ (borel Z) _ η ∧
    η.trim clopenSigma_le_borel = (originalFibreOldSigma_eq_clopen t ▸ e : @Measure Z (clopenSigma Z)) ∧
    let S := OriginalEssentialStone m
    letI : CompactSpace S := isCompact_iff_compactSpace.mp
      (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    letI : IsProbabilityMeasure η := hp
    let old := @Measure.prod B Z mB z0 (m.restrict A.val) e
    let b := (originalEssentialBaseLaw m).restrict (originalEssentialClopen m A)
    let s := coinProduct b η
    letI : MeasurableSpace (B × Z) := mB.prod z0
    letI : MeasurableSpace (S × Z) := borel _
    ∃ F : @ActualPrincipalCone (B × Z) (mB.prod z0) old ≃
        @ActualPrincipalCone (S × Z) (borel _) s,
      (∀ (C : (measurableConcreteSetAlgebra B).Event) u,
        (F u).1 (Prod.fst ⁻¹' (originalEssentialClopen m C : Set S)) =
          u.1 (Prod.fst ⁻¹' C.1)) ∧
      (∀ u v, ((F u).1.toSignedMeasure - (F v).1.toSignedMeasure).totalVariation univ =
        (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ) := by
  exact actualCompactPrincipalSlotPhysical1143 m A (originalFibreClopen_basis t)
    (originalFibreOldSigma_eq_clopen t) e

#print axioms originalFibreOldSigma_eq_clopen
#print axioms actualCanonicalPrincipalSlotPhysical
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
