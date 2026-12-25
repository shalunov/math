module

public import IU1143ChangingTheBaseRebasedCoordinateSum
public import IU1143ChangingTheBasePhysicalRebasedInsertionTV
public import IU1143ChangingTheBaseOriginalPhysicalUnmarkedTransfer

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option maxHeartbeats 800000

variable {X Y I : Type*} {Z : I → Type*}

abbrev actualRebasedBase : (Σ i,(X × Y) × Z i) → Y :=
  sumBandProjection (fun _ => coupledTargetBase)

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]

local instance (priority := 10000) rebasedPairMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) rebasedPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩

variable (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (ν : Measure Y)
variable (hx : α.map Prod.fst = μ) (hy : α.map Prod.snd = ν)
variable (A : I → Set X) (hA : ∀ i,MeasurableSet (A i))
variable (η : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (η i)] [∀ i,(η i).Regular]

omit [MeasurableSpace X] [BorelSpace X] in
include hy in
theorem actual_rebased_marginals_ac (i : I) :
    (targetPieceLaws α A η i).map coupledTargetBase ≪ ν := by
  let b := α.restrict ((Prod.fst : X × Y → X) ⁻¹' A i)
  let : b.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  change (coinProduct b (η i)).map (Prod.snd ∘ Prod.fst) ≪ ν
  rw [← Measure.map_map continuous_snd.measurable continuous_fst.measurable,
    coinProduct_map_fst, ← hy]
  exact (Measure.map_mono (show b ≤ α from Measure.restrict_le_self) continuous_snd.measurable).absolutelyContinuous

include hx hy hA in
theorem lift_rebased_coordinates
    (u : CoordinatePositiveL1 (sourcePieceLaws μ A η))
    (hu : Measure.sum (fun i => (u.1 i).map Prod.fst) = μ) :
    (sumBandLaw (targetPieceLaws α A η)
      (insertRebasedCoordinates α μ hx A hA η u)).map actualRebasedBase = ν :=
  (sumBandLaw_map _ _ (fun _ => coupledTargetBase)
    (fun _ => continuous_coupledTargetBase.measurable)).trans
      (insertRebasedCoordinates_target_marginal α μ ν hx hy A hA η u hu)

include hx hy hA in
theorem actual_rebased_full_family [IsFiniteMeasure ν]
    (u₀ : CoordinatePositiveL1 (sourcePieceLaws μ A η))
    (hu₀ : Measure.sum (fun i => (u₀.1 i).map Prod.fst) = μ) :
    let R := sumBandReferences (targetPieceLaws α A η)
    let P := allFullBandLiftLaw R actualRebasedBase ν
    Nonempty (AllFullBandLifts R actualRebasedBase ν) ∧
      GeneratedCompleteLiftFamily P actualRebasedBase ν ∧
      ∀ w : Measure (Σ i,(X × Y) × Z i), IsFiniteMeasure w →
        (CountablyGeneratedAC P w ↔ CountablyGeneratedAC R w) := by
  let b := targetPieceLaws α A η
  let R := sumBandReferences b
  let v := insertRebasedCoordinates α μ hx A hA η u₀
  let w : AllFullBandLifts R actualRebasedBase ν :=
    ⟨⟨sumBandLaw b v,inferInstance,sumBandLaw_mem b v⟩,lift_rebased_coordinates α μ ν hx hy A hA η u₀ hu₀⟩
  let k : ∀ i,(X × Y) × Z i → Y := fun _ => coupledTargetBase
  have hk (i : I) : Measurable (k i) := continuous_coupledTargetBase.measurable
  have hAC (z : Measure (Σ i,(X × Y) × Z i)) (_ : IsFiniteMeasure z)
      (hz : CountablyGeneratedAC R z) : z.map actualRebasedBase ≪ ν :=
    sumBandLaw_all_marginals_ac b k hk ν (actual_rebased_marginals_ac α ν hy A η) z hz
  refine ⟨⟨w⟩,allFullBandLiftLaw_complete R _ ν,fun z hz => ?_⟩
  exact allFullBandLiftLaw_same_generatedBand R (measurable_sumBandProjection k hk) ν w hAC z

include hx hy hA in
theorem actual_rebased_coordinates_overlap
    (u v : CoordinatePositiveL1 (sourcePieceLaws μ A η))
    (hu : Measure.sum (fun i => (u.1 i).map Prod.fst) = μ)
    (hv : Measure.sum (fun i => (v.1 i).map Prod.fst) = μ) :
    let r := sourcePieceLaws μ A η
    let b := targetPieceLaws α A η
    let U := insertRebasedCoordinates α μ hx A hA η
    overlapDistance (sumBandLaw b (U u)) (sumBandLaw b (U v)) =
      overlapDistance (sumBandLaw r u) (sumBandLaw r v) := by
  let r := sourcePieceLaws μ A η
  let b := targetPieceLaws α A η
  let U := insertRebasedCoordinates α μ hx A hA η
  have hOld (w : CoordinatePositiveL1 r)
      (hw : Measure.sum (fun i => (w.1 i).map Prod.fst) = μ) :
      sumBandLaw r w univ = μ univ := by
    let k : ∀ i,X × Z i → X := fun _ => Prod.fst
    have hk (i : I) : Measurable (k i) := continuous_fst.measurable
    rw [← hw, ← sumBandLaw_map r w k hk,
      Measure.map_apply (measurable_sumBandProjection k hk) MeasurableSet.univ,preimage_univ]
  have hNew (w : CoordinatePositiveL1 r)
      (hw : Measure.sum (fun i => (w.1 i).map Prod.fst) = μ) :
      sumBandLaw b (U w) univ = ν univ := by
    have h := congrArg (fun t : Measure Y => t univ)
      (lift_rebased_coordinates α μ ν hx hy A hA η w hw)
    rw [Measure.map_apply (measurable_sumBandProjection _ (fun _ => continuous_coupledTargetBase.measurable))
      MeasurableSet.univ,preimage_univ] at h
    exact h
  apply physicalOverlap_of_signedTV (sumBandLaw r u) (sumBandLaw r v) (sumBandLaw b (U u))
    (sumBandLaw b (U v))
    ((hOld u hu).trans (hOld v hv).symm) ((hNew u hu).trans (hNew v hv).symm)
  exact (sumBandLaw_TV_coords b (U u) (U v)).trans
    ((tsum_congr (insertRebasedCoordinates_slotTV α μ hx A hA η u v)).trans
      (sumBandLaw_TV_coords r u v).symm)

#print axioms actual_rebased_marginals_ac
#print axioms actual_rebased_full_family
#print axioms actual_rebased_coordinates_overlap
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
