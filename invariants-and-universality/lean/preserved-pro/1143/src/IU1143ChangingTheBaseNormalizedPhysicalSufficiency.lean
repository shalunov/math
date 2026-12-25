module
public import IU1143ChangingTheBaseRebasedFullFamily
public import IU1143ChangingTheBaseOriginalBankPrincipalCharts
public import PrintedComparisonMarkedIsometry

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
set_option maxHeartbeats 1200000
universe u
variable {X Y W I : Type u} {J : Type*} {Z : I → Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace W]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]
local instance (priority := 10000) suffPairMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) suffPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩

/-- Apply the published comparison to the full family of the actual joint
law and compose its embedding with the map that forgets the new base. -/
theorem normalizedActualChart_changingBase_sufficiency [Nonempty J]
    (H : J → Measure W) {q : W → Y} (hq : Measurable q)
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (ν : Measure Y) [IsFiniteMeasure ν]
    (hx : α.map Prod.fst=μ) (hy : α.map Prod.snd=ν)
    (hH : ∀ j, (H j).map q = ν)
    (A : I → Set X) (hA : ∀ i,MeasurableSet (A i))
    (η : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (η i)] [∀ i,(η i).Regular]
    (u₀ : CoordinatePositiveL1 (sourcePieceLaws μ A η))
    (hu₀ : Measure.sum (fun i => (u₀.1 i).map Prod.fst) = μ)
    (c cH : Cardinal.{u} → Y → Cardinal.{u})
    (hc : PrintedTailFields actualRebasedBase
      (allFullBandLiftLaw (sumBandReferences (targetPieceLaws α A η)) actualRebasedBase ν) ν c)
    (hcH : PrintedTailFields q H ν cH) (h : ∀ κ,∀ᵐ x∂ν,c κ x ≤ cH κ x) :
    let r := sourcePieceLaws μ A η
    let K := {u : CoordinatePositiveL1 r // Measure.sum (fun i => (u.1 i).map Prod.fst) = μ}
    ∃ T : K → Measure W, (∀ i,IsFiniteMeasure (T i) ∧ CountablyGeneratedAC H (T i) ∧
      (T i).map q = ν) ∧ ∀ i j, overlapDistance (T i) (T j) =
        overlapDistance (sumBandLaw r i.1) (sumBandLaw r j.1) := by
  let r := sourcePieceLaws μ A η
  let K := {u : CoordinatePositiveL1 r // Measure.sum (fun i => (u.1 i).map Prod.fst) = μ}
  let b := targetPieceLaws α A η
  let R := sumBandReferences b
  let Q := AllFullBandLifts R actualRebasedBase ν
  let P := allFullBandLiftLaw R actualRebasedBase ν
  obtain ⟨ha,hFull,_⟩ := actual_rebased_full_family α μ ν hx hy A hA η u₀ hu₀
  let : Nonempty Q := ha
  have hP (i : Q) : (P i).map actualRebasedBase = ν := i.2
  have hp : Measurable (actualRebasedBase (X := X) (Y := Y) (Z := Z)) :=
    measurable_sumBandProjection _ (fun _ => continuous_coupledTargetBase.measurable)
  obtain ⟨S,hS⟩ :=
    (printed_11_4_2_c_iff_marked_isometric_laws hp hq ν hP hH hFull c cH hc hcH).mp h
  let lift (i : K) : Q :=
    let v := insertRebasedCoordinates α μ hx A hA η i.1
    ⟨⟨sumBandLaw b v,inferInstance,sumBandLaw_mem b v⟩,lift_rebased_coordinates α μ ν hx hy A hA η i.1 i.2⟩
  exact ⟨fun i => S (lift i),fun i => hS.1 (lift i),fun i j =>
    (hS.2.2 (lift i) (lift j)).trans
      (actual_rebased_coordinates_overlap α μ ν hx hy A hA η i.1 j.1 i.2 j.2)⟩

#print axioms normalizedActualChart_changingBase_sufficiency
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
