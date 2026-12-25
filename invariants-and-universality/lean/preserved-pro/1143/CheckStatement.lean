module

import IU1143ChangingTheBasePrintedFullOriginal

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u

local instance (priority := 10000) checkPairMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) checkPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩
local instance checkRawMS {B : Type*} [MeasurableSpace B] :
    MeasurableSpace (OriginalRawStone B) := borel _
local instance checkRawBorel {B : Type*} [MeasurableSpace B] : BorelSpace (OriginalRawStone B) := ⟨rfl⟩

section OriginalFamilies
variable {S W B D : Type u} {I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace D]

set_option maxHeartbeats 4000000 in
example
    (G : I → Measure S) (H : J → Measure W) [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    {p : S → B} {q : W → D} (hp : Measurable p) (hq : Measurable q)
    (m₀ : Measure B) (n₀ : Measure D) [IsFiniteMeasure m₀] [IsFiniteMeasure n₀]
    (hG : ∀ i,(G i).map p=m₀) (hH : ∀ j,(H j).map q=n₀)
    (hGFull : GeneratedCompleteLiftFamily G p m₀) (hHFull : GeneratedCompleteLiftFamily H q n₀)
    (d : ℝ) (hd : 0 < d)
    (hDG : sSup {x : ℝ | ∃ i j,x=overlapDistance (G i) (G j)} = d)
    (hDH : sSup {x : ℝ | ∃ i j,x=overlapDistance (H i) (H j)} = d) :
    ∃ A : Set B, ∃ C : Set D,
      MeasurableSet A ∧ MeasurableSet C ∧
      UniformForcedTrace G p Aᶜ ∧ UniformForcedTrace H q Cᶜ ∧
      SingularRowsOnCuts (measurablePullbackBase hp) (branchingRows G (p := p) A) ∧
      SingularRowsOnCuts (measurablePullbackBase hq) (branchingRows H (p := q) C) ∧
      (∀ i j,overlapDistance (branchingRows G (p := p) A i)
        (branchingRows G (p := p) A j) = overlapDistance (G i) (G j)) ∧
      (∀ i j,overlapDistance (branchingRows H (p := q) C i)
        (branchingRows H (p := q) C j) = overlapDistance (H i) (H j)) ∧
      (m₀ A).toReal = d ∧ (n₀ C).toReal = d ∧
      let m := m₀.restrict A
      let n := n₀.restrict C
      let X := OriginalEssentialStone m
      let Y := OriginalEssentialStone n
      letI : CompactSpace X := isCompact_iff_compactSpace.mp
        (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp
        (essentialStoneBase_isClosed (originalBaseFullRadon n)).isCompact
      ∃ P : OriginalFibreBank p hp m, ∃ Q : OriginalFibreBank q hq n,
      (∀ w : Measure S,IsFiniteMeasure w →
        (CountablyGeneratedAC (branchingRows G (p := p) A) w ↔ CountablyGeneratedAC P.row w)) ∧
      (∀ w : Measure W,IsFiniteMeasure w →
        (CountablyGeneratedAC (branchingRows H (p := q) C) w ↔ CountablyGeneratedAC Q.row w)) ∧
      ∃ E : OriginalFibreDeck P, ∃ F : OriginalFibreDeck Q,
      ∃ ξ : PrintedRadonFibreDeck P E, ∃ ζ : PrintedRadonFibreDeck Q F,
        let U (i : P.slots) := FibreOfCardinal (P.type i)
        let V (j : Q.slots) := FibreOfCardinal (Q.type j)
        letI (i : P.slots) : MeasurableSpace (U i) := borel _
        letI (j : Q.slots) : MeasurableSpace (V j) := borel _
        letI (i : P.slots) : BorelSpace (U i) := ⟨rfl⟩
        letI (j : Q.slots) : BorelSpace (V j) := ⟨rfl⟩
        letI (i : P.slots) : IsProbabilityMeasure (ξ.law i) := ξ.prob i
        letI (j : Q.slots) : IsProbabilityMeasure (ζ.law j) := ζ.prob j
        let μ := originalEssentialBaseLaw m
        let ν := originalEssentialBaseLaw n
        let Aₛ (i : P.slots) := originalEssentialClopen m ⟨P.domain i,P.measurable_domain i⟩
        let Aₜ (j : Q.slots) := originalEssentialClopen n ⟨Q.domain j,Q.measurable_domain j⟩
        let T₀ := sumBandReferences (fun j => coinProduct (ν.restrict (Aₜ j)) (ζ.law j))
        letI : MeasurableSpace (Σ j : Q.slots,Y × V j) := SumBandSigma (fun j => Y × V j)
        let πₜ := sumBandProjection (fun _ => Prod.fst : ∀ j : Q.slots,Y × V j → Y)
        let T := allFullBandLiftLaw T₀ πₜ ν
        ∃ cH : Cardinal.{u} → Y → Cardinal.{u}, PrintedTailFields πₜ T ν cH ∧
          ((∃ f : I → J, ∀ i j,overlapDistance (H (f i)) (H (f j)) = overlapDistance (G i) (G j)) ↔
            PrintedCouplingTailCondition μ ν Aₛ ξ.law T πₜ cH) := by
  exact printed_11_4_3_changing_the_base G H hp hq m₀ n₀ hG hH hGFull hHFull d hd hDG hDH

#print axioms printed_11_4_3_changing_the_base
end OriginalFamilies
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
