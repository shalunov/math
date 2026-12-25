module

public import IU1143ChangingTheBaseActualCoupledMarkedFamily
public import IU1143ChangingTheBasePhysicalSlotSameNominalU

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {X Y W I : Type u} {J K M : Type*} {Z : I → Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace W]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]
local instance (priority := 10000) necessityPairBorelMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) necessityPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩

local instance (V : I → Type u) [∀ i,MeasurableSpace (V i)] :
    MeasurableSpace (Σ i,V i) := SumBandSigma V

/-- From a single extracted channel and joint law, construct the actual
full marked law family required by §11.4.2, with each of its conditions explicit. -/
theorem normalizedActualChart_coupling_laws_necessary [Nonempty K]
    (G : K → Measure (Σ i,X × Z i)) (H : J → Measure W)
    (P : M → Measure (Σ i,(X × Y) × Z i)) [∀ j,IsFiniteMeasure (P j)]
    {q : W → Y} (hq : Measurable q)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.Regular]
    (A : I → Clopens X) (η : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (η i)] [∀ i,(η i).Regular]
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : ∀ i,IsTopologicalBasis {C : Set (Z i) | IsClopen C})
    (F : PositiveBandArrow G H) (hF : PreservesPhysicalSingularity F)
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hL : ∀ (u : Measure (Σ i,X × Z i)) [IsFiniteMeasure u],CountablyGeneratedAC G u →
      (F.map u).map q = L.map (u.map (sumBandProjection (fun _ => Prod.fst))))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V,IsClopen U → IsClopen V → α (U ×ˢ V)=channelRestriction μ ν L U V)
    (hG : ∀ i,CountablyGeneratedAC G
      (sumBandReferences (sourcePieceLaws μ (fun j => (A j : Set X)) η) i))
    (hP : ∀ i,CountablyGeneratedAC
      (sumBandReferences (targetPieceLaws α (fun j => (A j : Set X)) η)) (P i))
    (hPm : ∀ i,(P i).map (sumBandProjection (fun _ => coupledTargetBase)) = ν)
    : ∃ T : M → Measure W,
      (∀ j, IsFiniteMeasure (T j) ∧ CountablyGeneratedAC H (T j) ∧ (T j).map q = ν) ∧
      MarkedBasePasting P T (sumBandProjection (fun _ => coupledTargetBase)) q ∧
      ∀ i j, overlapDistance (T i) (T j) = overlapDistance (P i) (P j) := by
  classical
  let r := sourcePieceLaws μ (fun j => (A j : Set X)) η
  let R := targetPieceLaws α (fun j => (A j : Set X)) η
  let (i : I) : IsFiniteMeasure (r i) := by
    unfold r sourcePieceLaws
    exact coinProduct_finite _ _
  let (i : I) : IsFiniteMeasure (R i) := by
    unfold R targetPieceLaws coupledSummand
    exact coinProduct_finite _ _
  let S (i : I) := (physicalSourceSlotArrow r F hG i).map (r i)
  let (i : I) : IsFiniteMeasure (S i) :=
    (physicalSourceSlotArrow r F hG i).finite _ (CountablyGeneratedAC.generator _ ())
  have hS (i : I) : CountablyGeneratedAC H (S i) :=
    (physicalSourceSlotArrow r F hG i).mem _ (CountablyGeneratedAC.generator _ ())
  have hDisjoint : Pairwise (Function.onFun Measure.MutuallySingular S) :=
    physicalSourceSlots_targetReferences_singular r F hG hF
  have hGrid (i : I) : ∃ U : Lp ℝ 1 (R i) →ₗᵢ[ℝ] Lp ℝ 1 (S i),
      (∀ f,0 ≤ f → 0 ≤ U f) ∧
      (∀ C : Set Y,MeasurableSet C → ∀ f,
        (∫ w in q ⁻¹' C,U f w ∂(S i)) =
          ∫ z in coupledTargetBase ⁻¹' C,f z ∂(R i)) := by
    let F₀ := physicalSourceSlotArrow r F hG i
    have hF₀ := physicalSourceSlotArrow_singular r F hG hF i
    have hChan (u : Measure (X × Z i)) [IsFiniteMeasure u]
        (hu : CountablyGeneratedAC (fun _ : Unit => r i) u) :
        (F₀.map u).map q = L.map (u.map Prod.fst) := by
      obtain ⟨D,_,hD⟩ := hu
      have hu' : u ≪ r i := hD.trans
        (Measure.absolutelyContinuous_sum_left fun _ : D => Measure.AbsolutelyContinuous.rfl)
      exact physicalSourceSlotArrow_channel r F hG (p := fun _ => Prod.fst) (q := q)
        (fun _ => continuous_fst.measurable) L hL i u hu'
    obtain ⟨U,hMarked,hMono,_,_,_⟩ :=
      original_physicalSlot_sameNominalU_marked_lattice (F := F₀)
        (hX := hX) (hY := hY) (hZ := hZ i)
        hF₀ L hq hChan α hα (A i) (η i) (CountablyGeneratedAC.generator _ ())
    exact ⟨U,fun _ hf => (map_zero U).symm.trans_le (hMono hf),hMarked⟩
  choose U hPos hMarked using hGrid
  exact actualCoupledPhysical_markedFamily R S U (p := fun _ => coupledTargetBase) (q := q)
    (fun _ => continuous_coupledTargetBase.measurable) hq hPos hMarked
    hS hDisjoint P ν hP hPm

#print axioms normalizedActualChart_coupling_laws_necessary
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
