module

public import IU1143BranchChannelExtraction
public import IU1143ChangingTheBasePhysicalDisjointUnionReadback
public import IU1143ChangingTheBaseNormalizedPhysicalNecessity
public import IU1143ChangingTheBaseNormalizedPhysicalSufficiency

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
set_option maxHeartbeats 1800000
universe u
variable {X Y W I : Type u} {J : Type*} {Z : I → Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace W]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]
local instance (priority := 10000) changeBasePairMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) changeBasePairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩
local instance (V : I → Type u) [∀ i,MeasurableSpace (V i)] :
    MeasurableSpace (Σ i,V i) := SumBandSigma V

/-- Complete changing-base iff at the literal normalized physical
source chart. The source and target are full law families. The
embedding is unmarked. The right-hand side uses the *same* physical
Radon coupling and actual rebased intrinsic tail counts; each
cardinal comparison is separately a.e. under the target law. -/
theorem changingBase1143_normalizedPhysical_iff [Nonempty X] [Nonempty J]
    (H : J → Measure W) [∀ j,IsFiniteMeasure (H j)]
    {q : W → Y} (hq : Measurable q)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.Regular]
    (hMass : μ univ=ν univ) (hH : ∀ j,(H j).map q=ν)
    (hHFull : GeneratedCompleteLiftFamily H q ν)
    (A : I → Clopens X) (η : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (η i)] [∀ i,(η i).Regular]
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : ∀ i,IsTopologicalBasis {C : Set (Z i) | IsClopen C})
    (u₀ : CoordinatePositiveL1 (sourcePieceLaws μ (fun i => (A i : Set X)) η))
    (hu₀ : Measure.sum (fun i => (u₀.1 i).map Prod.fst) = μ)
    (cH : Cardinal.{u}→Y→Cardinal.{u}) (hcH : PrintedTailFields q H ν cH) :
    let r := sourcePieceLaws μ (fun i => (A i : Set X)) η
    let k : ∀ i,X × Z i → X := fun _ => Prod.fst
    let p := sumBandProjection k
    let hp : Measurable p := measurable_sumBandProjection k (fun _ => continuous_fst.measurable)
    let K := AllFullBandLifts (sumBandReferences r) p μ
    let G := allFullBandLiftLaw (sumBandReferences r) p μ
    SingularRowsOnCuts (measurablePullbackBase hp) G →
    ((∃ f : K → J, ∀ i j,overlapDistance (H (f i)) (H (f j)) = overlapDistance (G i) (G j)) ↔
      (∃ α : Measure (X × Y), ∃ hfin : IsFiniteMeasure α,
        letI : IsFiniteMeasure α := hfin
        α.Regular ∧ α.map Prod.fst=μ ∧ α.map Prod.snd=ν ∧
        ∃ c : Cardinal.{u}→Y→Cardinal.{u},
          PrintedTailFields actualRebasedBase
            (allFullBandLiftLaw
              (sumBandReferences (targetPieceLaws α (fun i => (A i : Set X)) η)) actualRebasedBase ν)
              ν c ∧
          ∀ κ,∀ᵐ y∂ν,c κ y≤cH κ y)) := by
  classical
  let r := sourcePieceLaws μ (fun i => (A i : Set X)) η
  let k : ∀ i,X × Z i → X := fun _ => Prod.fst
  let p := sumBandProjection k
  have hp : Measurable p := measurable_sumBandProjection k (fun _ => continuous_fst.measurable)
  let G₀ := sumBandReferences r
  let K := AllFullBandLifts G₀ p μ
  let G := allFullBandLiftLaw G₀ p μ
  let w₀ : K := ⟨⟨sumBandLaw r u₀,inferInstance,sumBandLaw_mem r u₀⟩,
    (sumBandLaw_map r u₀ k (fun _ => continuous_fst.measurable)).trans hu₀⟩
  let : Nonempty K := ⟨w₀⟩
  have hG (i : K) : (G i).map p = μ := i.2
  have hGen : ∀ i,CountablyGeneratedAC G (sumBandReferences r i) := by
    intro i
    have hAC : ∀ a : Measure (Σ i,X × Z i),IsFiniteMeasure a → CountablyGeneratedAC G₀ a → a.map p ≪ μ := by
      intro a _ ha
      apply sumBandLaw_all_marginals_ac r k (fun _ => continuous_fst.measurable) μ _ a ha
      intro j
      let : (μ.restrict (A j : Set X)).Regular :=
        Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ (A j : Set X))
      change (coinProduct (μ.restrict (A j)) (η j)).map Prod.fst ≪ μ
      rw [coinProduct_map_fst]
      exact Measure.restrict_le_self.absolutelyContinuous
    let : IsFiniteMeasure (r i) := by
      unfold r sourcePieceLaws
      exact coinProduct_finite _ _
    let : IsFiniteMeasure (G₀ i) := Measure.isFiniteMeasure_map _ _
    exact (allFullBandLiftLaw_same_generatedBand G₀ hp μ w₀ hAC _).mpr
      (CountablyGeneratedAC.generator G₀ i)
  have hA : ∀ i,MeasurableSet (A i : Set X) := fun i => (A i).isClopen.isOpen.measurableSet
  intro _ _ _ _ _ _ hBranch
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨F,L,α,hfin,hreg,hx,hy,hF,hL,_,hα⟩ :=
      branchingUnmarkedPhysical_extract_actualCoupling G (fun i => H (f i)) H hp hq μ ν
        hG (fun i => hH (f i)) hMass (allFullBandLiftLaw_complete G₀ p μ) hBranch hf
        (fun i => CountablyGeneratedAC.generator H (f i)) hX hY
    let : IsFiniteMeasure α := hfin
    let : α.Regular := hreg
    let R := sumBandReferences (targetPieceLaws α (fun i => (A i : Set X)) η)
    let Q := AllFullBandLifts R (actualRebasedBase (X := X) (Y := Y) (Z := Z)) ν
    let P := allFullBandLiftLaw R (actualRebasedBase (X := X) (Y := Y) (Z := Z)) ν
    obtain ⟨ha,hFull,_⟩ := actual_rebased_full_family α μ ν hx hy _ hA η u₀ hu₀
    let : Nonempty Q := ha
    have hP (a : Q) : (P a).map actualRebasedBase = ν := a.2
    have hqP : Measurable (actualRebasedBase (X := X) (Y := Y) (Z := Z)) :=
      measurable_sumBandProjection _ (fun _ => continuous_coupledTargetBase.measurable)
    obtain ⟨c,hc⟩ := actualPrintedTailFields_exist P hqP ν hP
    refine ⟨α,hfin,hreg,hx,hy,c,hc,?_⟩
    exact normalizedActualChart_coupling_counts_necessary G H P hq μ ν A η hX hY hZ F hF
      L hL α hα hGen (fun a => a.1.2.2) hP hH hFull c cH hc hcH
  · rintro ⟨α,hfin,hreg,hx,hy,c,hc,hCount⟩
    let : IsFiniteMeasure α := hfin
    let : α.Regular := hreg
    obtain ⟨T,hT,hDist⟩ := normalizedActualChart_changingBase_sufficiency
      H hq α μ ν hx hy hH _ hA η u₀ hu₀ c cH hc hcH hCount
    let inCoords (v : K) :
        {u : CoordinatePositiveL1 r // Measure.sum (fun i => (u.1 i).map Prod.fst)=μ} := by
      let z := (sumBandLawEquiv r).symm v.1
      have hz : sumBandLaw r z = G v := congrArg Subtype.val ((sumBandLawEquiv r).apply_symm_apply v.1)
      exact ⟨z,(sumBandLaw_map r z k (fun _ => continuous_fst.measurable)).symm.trans
        ((congrArg (fun a => a.map p) hz).trans v.2)⟩
    have hBack (v : K) : sumBandLaw r (inCoords v).1 = G v :=
      congrArg Subtype.val ((sumBandLawEquiv r).apply_symm_apply v.1)
    have hIdx (v : K) : ∃ j,H j = T (inCoords v) := by
      let : IsFiniteMeasure (T (inCoords v)) := (hT (inCoords v)).1
      exact hHFull _ (hT (inCoords v)).2.1 (hT (inCoords v)).2.2
    choose f hf using hIdx
    refine ⟨f,?_⟩
    intro i j
    rw [hf i,hf j]
    exact (hDist (inCoords i) (inCoords j)).trans (congrArg₂ overlapDistance (hBack i) (hBack j))

#print axioms changingBase1143_normalizedPhysical_iff
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
