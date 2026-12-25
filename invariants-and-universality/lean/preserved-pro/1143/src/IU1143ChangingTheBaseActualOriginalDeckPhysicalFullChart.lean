module

public import PrintedLocalMultiplicity1141
public import IU1143ChangingTheBaseWholePhysicalFullLifts
public import IU1143ChangingTheBaseCanonicalPrincipalSlot

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals

noncomputable section
universe u
variable {S B : Type u} {I : Type*} [MeasurableSpace S] [mB : MeasurableSpace B]
variable {p : S → B} {hp : Measurable p}
variable (m : Measure B) [IsFiniteMeasure m]
variable (G : I → Measure S) [∀ i,IsFiniteMeasure (G i)]

local instance wholeDeckRawMS : MeasurableSpace (OriginalRawStone B) := borel _
local instance wholeDeckRawBorel : BorelSpace (OriginalRawStone B) := ⟨rfl⟩
local instance wholeDeckProduct {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    MeasurableSpace (X × Y) := borel _
local instance wholeDeckProductBorel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    BorelSpace (X × Y) := ⟨rfl⟩

set_option maxHeartbeats 2500000 in
/-- Under the proved original Maharam chart, the entire old band
and all its full lifts go to the literal essential Stone carrier.
Each physical coordinate uses the Radon representative of its
original fair coin law; none is replaced by a different law. -/
theorem actualOriginalDeck_physicalFullChart
    (P : OriginalFibreBank p hp m) (D : OriginalFibreDeck P)
    (L : MarkedPositiveCoordinates G
      (fun j : P.slots => (m.restrict (P.domain j)).prod (D.laws (P.type j))) p (fun _ => Prod.fst)) :
    let X := OriginalEssentialStone m
    letI : CompactSpace X := isCompact_iff_compactSpace.mp
      (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
    let Z (j : P.slots) := FibreOfCardinal (P.type j)
    ∃ η : ∀ j,@Measure (Z j) (borel (Z j)),
      ∃ hProb : ∀ j,@IsProbabilityMeasure (Z j) (borel _) (η j),
      ∃ hReg : ∀ j,@Measure.Regular (Z j) (borel _) _ (η j),
      (∀ j, (η j).trim clopenSigma_le_borel =
        (originalFibreOldSigma_eq_clopen (RelativeFibreShape.ofCardinal (P.type j)) ▸
          D.laws (P.type j) : @Measure (Z j) (clopenSigma _))) ∧
      letI (j : P.slots) : MeasurableSpace (Z j) := borel _
      letI (j : P.slots) : BorelSpace (Z j) := ⟨rfl⟩
      letI (j : P.slots) : IsProbabilityMeasure (η j) := hProb j
      letI (j : P.slots) : (η j).Regular := hReg j
      let μ := originalEssentialBaseLaw m
      let A (j : P.slots) := (originalEssentialClopen m ⟨P.domain j,P.measurable_domain j⟩ : Set X)
      let r (j : P.slots) := coinProduct (μ.restrict (A j)) (η j)
      let W := Σ j : P.slots, X × Z j
      let : MeasurableSpace W := SumBandSigma (fun j => X × Z j)
      let H := sumBandReferences r
      let q := sumBandProjection (fun _ => Prod.fst : ∀ j : P.slots,X × Z j → X)
      (∀ w : SourcePositiveL1 H, w.1.map q ≪ μ) ∧
      ∃ E : SourcePositiveL1 G ≃ SourcePositiveL1 H,
        (∀ (u : SourcePositiveL1 G) (C : (measurableConcreteSetAlgebra B).Event),
          ((E u).1.map q) (originalEssentialClopen m C) = (u.1.map p) C.1) ∧
        (∀ u v : SourcePositiveL1 G,
          let : IsFiniteMeasure u.1 := u.2.1
          let : IsFiniteMeasure v.1 := v.2.1
          let : IsFiniteMeasure (E u).1 := (E u).2.1
          let : IsFiniteMeasure (E v).1 := (E v).2.1
          ((E u).1.toSignedMeasure-(E v).1.toSignedMeasure).totalVariation univ =
            (u.1.toSignedMeasure-v.1.toSignedMeasure).totalVariation univ) ∧
        (∀ u : SourcePositiveL1 G, (E u).1.map q = μ ↔ u.1.map p = m) := by
  classical
  let X := OriginalEssentialStone m
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
  let Z (j : P.slots) := FibreOfCardinal (P.type j)
  let (κ : Cardinal.{u}) : IsProbabilityMeasure (D.laws κ) := D.prob _
  choose η hProb hReg hTrim F hMark hTV using
    fun j : P.slots => actualCanonicalPrincipalSlotPhysical m ⟨P.domain j,P.measurable_domain j⟩
      (RelativeFibreShape.ofCardinal (P.type j)) (D.laws (P.type j))
  refine ⟨η,hProb,hReg,hTrim,?_⟩
  let (j : P.slots) : MeasurableSpace (Z j) := borel _
  let (j : P.slots) : BorelSpace (Z j) := ⟨rfl⟩
  let (j : P.slots) : IsProbabilityMeasure (η j) := hProb j
  let (j : P.slots) : (η j).Regular := hReg j
  let μ := originalEssentialBaseLaw m
  let A (j : P.slots) := (originalEssentialClopen m ⟨P.domain j,P.measurable_domain j⟩ : Set X)
  let r (j : P.slots) := coinProduct (μ.restrict (A j)) (η j)
  let W := Σ j : P.slots, X × Z j
  let : MeasurableSpace W := SumBandSigma (fun j => X × Z j)
  let H := sumBandReferences r
  let k : ∀ j : P.slots,X × Z j → X := fun _ => Prod.fst
  let q := sumBandProjection k
  have hk (j : P.slots) : Measurable (k j) := continuous_fst.measurable
  have hAC (w : SourcePositiveL1 H) : w.1.map q ≪ μ := by
    apply sumBandLaw_all_marginals_ac r k hk μ ?_ w.1 w.2.2
    intro i
    let : (μ.restrict (A i)).Regular :=
      Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ (A i))
    change (coinProduct (μ.restrict (A i)) (η i)).map Prod.fst ≪ μ
    rw [coinProduct_map_fst]
    exact Measure.restrict_le_self.absolutelyContinuous
  refine ⟨hAC,?_⟩
  let (j : P.slots) : MeasurableSpace (B × Z j) :=
    mB.prod (relativeFibreMeasurable (RelativeFibreShape.ofCardinal (P.type j)))
  let o (j : P.slots) : Measure (B × Z j) :=
    @Measure.prod B (Z j) mB (relativeFibreMeasurable (RelativeFibreShape.ofCardinal (P.type j)))
      (m.restrict (P.domain j)) (D.laws (P.type j))
  let top : (measurableConcreteSetAlgebra B).Event := ⟨univ,(measurableConcreteSetAlgebra B).univ_mem⟩
  have hTop : (originalEssentialClopen m top : Set X) = univ := by
    change Subtype.val ⁻¹' rawStoneHat (measurableConcreteSetAlgebra B) top = _
    rw [show rawStoneHat (measurableConcreteSetAlgebra B) top = univ from rawStoneHat_univ _,
      preimage_univ]
  have hMass (j : P.slots) (u : ActualPrincipalCone (o j)) : (F j u).1 univ = u.1 univ := by
    have hh := hMark j top u
    change (F j u).1 (Prod.fst ⁻¹' (originalEssentialClopen m top : Set X)) =
      u.1 (Prod.fst ⁻¹' (univ : Set B)) at hh
    rw [hTop,preimage_univ,preimage_univ] at hh
    exact hh
  let E := actualWholePhysicalCarrier o r F hMass L
  have hCuts (u : SourcePositiveL1 G) (C : (measurableConcreteSetAlgebra B).Event) :
      ((E u).1.map q) (originalEssentialClopen m C) = (u.1.map p) C.1 :=
    actualWholePhysicalCarrier_marked_cut o r F hMass L k hk C.1 C.2
      (originalEssentialClopen m C) (originalEssentialClopen m C).isClopen.isOpen.measurableSet
      (fun j v => hMark j C v) u
  refine ⟨E,hCuts,actualWholePhysicalCarrier_signedTV o r F hMass L hTV,?_⟩
  intro u
  exact physicalCarrier_fullMarginal_iff m μ E (originalEssentialClopen m)
    (originalEssentialClopen_surjective m) (originalEssentialBaseLaw_hat m) hCuts hAC
    (originalEssentialBase_clopen_basis m) u

#print axioms actualOriginalDeck_physicalFullChart
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
