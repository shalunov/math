module

public import IU1143ChangingTheBaseOriginalPhysicalUnmarkedTransfer
public import IU1143ChangingTheBaseActualOriginalDeckPhysicalFullChart
public import IU1143ChangingTheBaseOriginalBankPrincipalCharts
public import IU1143ChangingTheBaseNormalizedPhysicalIff
public import IU1143ChangingTheBaseActualOriginalForcedPairNormalization

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u

local instance (priority := 10000) outerPairMS {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel _
local instance (priority := 10000) outerPairBorel {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] : BorelSpace (P × Q) := ⟨rfl⟩
local instance outerRawMS {B : Type*} [MeasurableSpace B] :
    MeasurableSpace (OriginalRawStone B) := borel _
local instance outerRawBorel {B : Type*} [MeasurableSpace B] : BorelSpace (OriginalRawStone B) := ⟨rfl⟩

/-- The physical Radon deck uses the actual original coin laws.
The identity of their coarse trims is part of its data. -/
structure PrintedRadonFibreDeck {S B : Type u} [MeasurableSpace S] [MeasurableSpace B]
    {p : S → B} {hp : Measurable p} {m : Measure B}
    (P : OriginalFibreBank p hp m) (D : OriginalFibreDeck P) where
  law : ∀ i : P.slots,@Measure (FibreOfCardinal (P.type i)) (borel _)
  prob : ∀ i,@IsProbabilityMeasure _ (borel _) (law i)
  regular : ∀ i,@Measure.Regular _ (borel _) _ (law i)
  trim_eq : ∀ i,(law i).trim clopenSigma_le_borel =
    (originalFibreOldSigma_eq_clopen (RelativeFibreShape.ofCardinal (P.type i)) ▸
      D.laws (P.type i) : @Measure (FibreOfCardinal (P.type i)) (clopenSigma _))

section FinalComparison
variable {X Y W I : Type u} {J : Type*} {Z : I → Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace W]
variable [∀ i,TopologicalSpace (Z i)] [∀ i,CompactSpace (Z i)] [∀ i,T2Space (Z i)]
variable [∀ i,MeasurableSpace (Z i)] [∀ i,BorelSpace (Z i)]

/-- The literal existence condition in the printed corollary,
with intrinsic tail fields on the complete rebased full lift band. -/
def PrintedCouplingTailCondition (μ : Measure X) (ν : Measure Y)
    (A : I → Clopens X) (η : ∀ i,Measure (Z i)) [∀ i,IsProbabilityMeasure (η i)]
    (_H : J → Measure W) (_q : W → Y) (cH : Cardinal.{u} → Y → Cardinal.{u}) : Prop :=
  ∃ α : Measure (X × Y), ∃ hfin : IsFiniteMeasure α,
    letI : IsFiniteMeasure α := hfin
    α.Regular ∧ α.map Prod.fst=μ ∧ α.map Prod.snd=ν ∧
    ∃ c : Cardinal.{u}→Y→Cardinal.{u},
      PrintedTailFields actualRebasedBase
        (allFullBandLiftLaw
          (sumBandReferences (targetPieceLaws α (fun i => (A i : Set X)) η)) actualRebasedBase ν)
        ν c ∧
      ∀ κ,∀ᵐ y∂ν,c κ y≤cH κ y
end FinalComparison

section OriginalFamilies
variable {S W B D : Type u} {I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace D]

set_option maxHeartbeats 4000000 in
/-- §11.4.3, Changing the base. Start from the two actual original
full fixed-marginal families with the same positive TV
diameter (the repository overlap convention). Remove the actual
forced parts. The output chooses their original Maharam banks
and actual Stone Radon representatives. An arbitrary unmarked TV
embedding of the original rows exists iff some genuine Radon
coupling has every intrinsic rebased cumulative count at most its
target counterpart, separately a.e. for each cardinal. -/
theorem printed_11_4_3_changing_the_base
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
  classical
  let : Nonempty I := originalOverlapRange_nonempty_index G d hd hDG
  let : Nonempty J := originalOverlapRange_nonempty_index H d hd hDH
  obtain ⟨A, C, hA, hC, hAforced, hCforced, hAm, hCm, hAF, hCF, hAB, hCB, hAD, hCD,
    _, _, _, _, hdA, hdC, hmOld, hmPos, _, _, _⟩ :=
    original_two_forcedParts_normalization_at_common_positive_sup
      G H hp hq m₀ n₀ hG hH hGFull hHFull d hd hDG hDH
  refine ⟨A,C,hA,hC,hAforced,hCforced,hAB,hCB,hAD,hCD,hdA,hdC,?_⟩
  let m := m₀.restrict A
  let n := n₀.restrict C
  let G' := branchingRows G (p := p) A
  let H' := branchingRows H (p := q) C
  let X := OriginalEssentialStone m
  let Y := OriginalEssentialStone n
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (essentialStoneBase_isClosed (originalBaseFullRadon n)).isCompact
  obtain ⟨P,E,hSpanₛ,⟨Lₛ⟩⟩ := actualOriginalBank_markedPrincipalChart hp m G' hAm
  obtain ⟨Q,F,hSpanₜ,⟨Lₜ⟩⟩ := actualOriginalBank_markedPrincipalChart hq n H' hCm
  obtain ⟨η,ηprob,ηreg,ηtrim,_,eₛ,_,hTVₛ,hLiftₛ⟩ :=
    actualOriginalDeck_physicalFullChart m G' P E Lₛ
  obtain ⟨θ,θprob,θreg,θtrim,_,eₜ,_,hTVₜ,hLiftₜ⟩ :=
    actualOriginalDeck_physicalFullChart n H' Q F Lₜ
  let ξ : PrintedRadonFibreDeck P E := ⟨η,ηprob,ηreg,ηtrim⟩
  let ζ : PrintedRadonFibreDeck Q F := ⟨θ,θprob,θreg,θtrim⟩
  refine ⟨P,Q,hSpanₛ,hSpanₜ,E,F,ξ,ζ,?_⟩
  let U (i : P.slots) := FibreOfCardinal (P.type i)
  let V (j : Q.slots) := FibreOfCardinal (Q.type j)
  let (i : P.slots) : MeasurableSpace (U i) := borel _
  let (j : Q.slots) : MeasurableSpace (V j) := borel _
  let (i : P.slots) : BorelSpace (U i) := ⟨rfl⟩
  let (j : Q.slots) : BorelSpace (V j) := ⟨rfl⟩
  let (i : P.slots) : IsProbabilityMeasure (η i) := ηprob i
  let (j : Q.slots) : IsProbabilityMeasure (θ j) := θprob j
  let (i : P.slots) : (η i).Regular := ηreg i
  let μ := originalEssentialBaseLaw m
  let ν := originalEssentialBaseLaw n
  let Aₛ (i : P.slots) := originalEssentialClopen m ⟨P.domain i,P.measurable_domain i⟩
  let Aₜ (j : Q.slots) := originalEssentialClopen n ⟨Q.domain j,Q.measurable_domain j⟩
  let rc := sourcePieceLaws μ (fun i => (Aₛ i : Set X)) η
  let R₀ := sumBandReferences rc
  let T₀ := sumBandReferences (fun j => coinProduct (ν.restrict (Aₜ j)) (θ j))
  let : MeasurableSpace (Σ i : P.slots,X × U i) := SumBandSigma (fun i => X × U i)
  let : MeasurableSpace (Σ j : Q.slots,Y × V j) := SumBandSigma (fun j => Y × V j)
  let πₛ := sumBandProjection (fun _ => Prod.fst : ∀ i : P.slots,X × U i → X)
  let πₜ := sumBandProjection (fun _ => Prod.fst : ∀ j : Q.slots,Y × V j → Y)
  let R := allFullBandLiftLaw R₀ πₛ μ
  let T := allFullBandLiftLaw T₀ πₜ ν
  let K := AllFullBandLifts R₀ πₛ μ
  let M := AllFullBandLifts T₀ πₜ ν
  have hπₛ : Measurable πₛ := measurable_sumBandProjection _ (fun _ => continuous_fst.measurable)
  have hπₜ : Measurable πₜ := measurable_sumBandProjection _ (fun _ => continuous_fst.measurable)
  let e : I → K := physicalImageOfOldRow m μ eₛ hLiftₛ hAm
  let f : J → M := physicalImageOfOldRow n ν eₜ hLiftₜ hCm
  let i₀ : I := Classical.choice inferInstance
  let j₀ : J := Classical.choice inferInstance
  let : Nonempty K := ⟨e i₀⟩
  let : Nonempty M := ⟨f j₀⟩
  have hmPhys : μ univ = ν univ := by
    rw [show μ univ=m univ from originalEssentialBaseLaw_mass m,
      show ν univ=n univ from originalEssentialBaseLaw_mass n]
    exact hmOld
  have hUp : μ univ ≠ 0 := by
    rw [show μ univ=m univ from originalEssentialBaseLaw_mass m]
    exact hmPos
  have : Nonempty X := by
    have hUno : (univ : Set X) ≠ ∅ := by
      intro h
      apply hUp
      rw [h,measure_empty]
    obtain ⟨x,_⟩ := Set.nonempty_iff_ne_empty.mpr hUno
    exact ⟨x⟩
  have hBPhys := physicalFullLiftRows_branching hp hπₛ m μ eₛ hLiftₛ hTVₛ hAm
    (originalEssentialBaseLaw_mass m).symm hAB
  have hMono : ∀ a : M,(T a).map πₜ=ν := fun a => a.2
  obtain ⟨cH,hcH⟩ := actualPrintedTailFields_exist T hπₜ ν hMono
  refine ⟨cH,hcH,?_⟩
  let u₀ := (sumBandLawEquiv rc).symm (e i₀).1
  have hBack : sumBandLaw rc u₀ = (e i₀).1.1 :=
    congrArg Subtype.val ((sumBandLawEquiv rc).apply_symm_apply (e i₀).1)
  have hu₀ : Measure.sum (fun i => (u₀.1 i).map Prod.fst) = μ :=
    (sumBandLaw_map rc u₀ _ (fun _ => continuous_fst.measurable)).symm.trans
      ((congrArg (fun a => a.map πₛ) hBack).trans (e i₀).2)
  have hPhys := (changingBase1143_normalizedPhysical_iff T hπₜ μ ν hmPhys hMono
    (allFullBandLiftLaw_complete T₀ πₜ ν) Aₛ η (originalEssentialBase_clopen_basis m)
    (originalEssentialBase_clopen_basis n)
    (fun i => originalFibreClopen_basis (RelativeFibreShape.ofCardinal (P.type i)))
    u₀ hu₀ cH hcH) hBPhys
  have he : Surjective e := physicalImageOfOldRow_surjective m μ eₛ hLiftₛ hAm hAF
  have hf : Surjective f := physicalImageOfOldRow_surjective n ν eₜ hLiftₜ hCm hCF
  have hMap := unmarkedIsometricMap_iff_of_surjective_law_charts e f he hf
    (fun i j => overlapDistance (G i) (G j)) (fun i j => overlapDistance (H i) (H j))
    (fun i j => overlapDistance (R i) (R j)) (fun i j => overlapDistance (T i) (T j))
    (fun i j => (physicalImageOfOldRow_overlap hp hπₛ m μ eₛ hLiftₛ hTVₛ hAm i j).trans (hAD i j))
    (fun i j => (physicalImageOfOldRow_overlap hq hπₜ n ν eₜ hLiftₜ hTVₜ hCm i j).trans (hCD i j))
  exact hMap.trans hPhys

#print axioms printed_11_4_3_changing_the_base
end OriginalFamilies
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
