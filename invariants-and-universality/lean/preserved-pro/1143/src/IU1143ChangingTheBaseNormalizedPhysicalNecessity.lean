module

public import IU1143ActualChartMarkedLaws
public import PrintedComparisonMarkedIsometry

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X Y W I : Type u} {J K M : Type*} {Z : I → Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace W]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]
local instance (priority := 10000) necessityCountPairBorelMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) necessityCountPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩

local instance (V : I → Type u) [∀ i,MeasurableSpace (V i)] :
    MeasurableSpace (Σ i,V i) := SumBandSigma V

/-- Complete physical necessity after actual channel extraction.
The original section is the same for every component. All
rectangle mass, singularity, closure, global gluing and marked
pasting are proved; the final comparison is the literal §11.4.2.
The only interface inputs are the actual extracted channel and
the already constructed original/rebased full families. -/
theorem normalizedActualChart_coupling_counts_necessary [Nonempty J] [Nonempty K] [Nonempty M]
    (G : K → Measure (Σ i,X × Z i)) (H : J → Measure W) [∀ j,IsFiniteMeasure (H j)]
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
    (hH : ∀ j,(H j).map q = ν)
    (hFull : GeneratedCompleteLiftFamily P (sumBandProjection (fun _ => coupledTargetBase)) ν)
    (cP cH : Cardinal.{u}→Y→Cardinal.{u})
    (hcP : PrintedTailFields (sumBandProjection (fun _ => coupledTargetBase)) P ν cP)
    (hcH : PrintedTailFields q H ν cH) :
    ∀ κ,∀ᵐ x∂ν,cP κ x ≤ cH κ x := by
  have hp : Measurable (sumBandProjection
      (fun _ => coupledTargetBase : ∀ i : I, (X × Y) × Z i → Y)) :=
    measurable_sumBandProjection _ (fun _ => continuous_coupledTargetBase.measurable)
  apply (printed_11_4_2_c_iff_marked_isometric_laws hp hq ν hPm hH hFull cP cH hcP hcH).mpr
  exact normalizedActualChart_coupling_laws_necessary G H P hq μ ν A η hX hY hZ F hF L hL α hα hG hP hPm

#print axioms normalizedActualChart_coupling_counts_necessary
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
