import IUEndUniversalSameBank
import IUEndUniversalHaarCalibration
import IUEndUniversalCalibratedThreshold
import IUEndUniversalThresholdCriterion

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f g o m

def EndUniversalHaarSharedQuota {X : Type f} [MeasurableSpace X]
    {Z : Type g} [MeasurableSpace Z] {J : Type v}
    (F : Setoid Z) (E : Setoid X) (R : J→X→Set (FairTape×FairTape))
    (U : Set J) (ε : J→unitInterval) : Prop :=
  ∃ (r : Z→X) (μ : Measure (FairTape×FairTape)),Measurable r ∧
    (∀ x y,F.r x y↔E.r (r x) (r y)) ∧ μ∈EndExactFairCouplings ∧
      ∀ i∈U,∀ x,endUniversal_AtQuota (ε i) (μ (R i (r x)))

/-- Corollary 18.2.2 with the single bank fixed before every target,
subfamily and quota. The positive-rank and terminal readings of
`EndUniversalThresholdCriterion` are the three companion theorems
`endUniversal_threshold_proper_criterion`,
`endUniversal_threshold_terminal_least_cap_criterion` and
`endUniversal_threshold_terminal_no_cap_criterion`. -/
theorem printed_endUniversal_single_family
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hE : let L := (instantiatedPrintedIntervalTheorem a hc).L
      Chapter1.Reduces (FS L a).rel E.r ∧ Chapter1.Reduces E.r (FS L a).rel)
    (j : J→Ordinal.{u}) (hj : EndUniversalExtremal (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j) :
    let M := instantiatedPrintedIntervalTheorem a hc
    let L := M.L
    ∃ (p : X→(FS L a).carrier) (mp : Measurable p)
      (ep : ∀ x y,E.r x y↔(FS L a).rel (p x) (p y))
      (e : X→FairTape) (he : MeasurableEmbedding e),
      let B := endUniversal_explicitHaarBank hc ha M E.r S T Q p mp ep j hj.1 e he
      EndUniversalBankTests.{u,v,w,z,f,g} (a:=a) L E.r S T Q B ∧
      (∀ (U : Set J) (Z : Type g) [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
          (F : Setoid Z),MeasurableSet {p : Z×Z | F.r p.1 p.2} →
          ∀ ε : J→unitInterval,
          let crit := EndUniversalThresholdCriterion (a:=a) L F U j ε
          (crit↔EndUniversalHaarSharedQuota F E B.R U ε) ∧
          (crit↔∃ r : Z→X,Measurable r ∧ (∀ x y,F.r x y↔E.r (r x) (r y)) ∧
            ∀ i∈U,∃ μ∈EndExactFairCouplings,∀ x,endUniversal_AtQuota (ε i) (μ (B.R i (r x))))) ∧
      (∀ (U : Set J) (Z : Type g) [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
          (F : Setoid Z),MeasurableSet {p : Z×Z | F.r p.1 p.2} →
          ∀ (ε : J→unitInterval) (Ω : Type o) [MeasurableSpace Ω] (C : EndUniversalCalibration Ω),
          let crit := EndUniversalThresholdCriterion (a:=a) L F U j ε
          (crit↔EndUniversalSharedQuota F E B.K e U ε C) ∧
          (crit↔EndUniversalSeparateQuota F E B.K e U ε C)) ∧
      (∀ (U : Set J) (b : Ordinal.{u}),0<b → ∀ hcB : Countable (Iio b),
          ¬EndUniversalFixedScores (FS (instantiatedPrintedIntervalTheorem b hcB).L b).rel E.r U B.R (fun p=>0<p) →
          ∀ φ : endMenuActualDiagram hcB→X, Measurable φ →
          (∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule) b x y ↔
            E.r (φ x) (φ y)) →
          EndMenuFixedCopyTail.{u,v,f,m} hcB E (fun i : U=>B.R i.val) φ) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  obtain ⟨p,mp,ep⟩ := hE.2
  let := upgradeStandardBorel X
  obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
  let B := endUniversal_explicitHaarBank hc ha M E.r S T Q p mp ep j hj.1 e he
  have bank := endUniversal_explicitHaarBank_tests hc ha M E.r S T Q hE.1 p mp ep j hj e he
  have event (i : J) (x : X) : endUniversal_classReadout endUniversal_HaarCalibration (B.K i) e x=B.R i x :=
    endUniversal_HaarClassReadout_eq (B.K i) e x
  have one : endUniversal_HaarCalibration.mass=1 := rfl
  have Qeq : endUniversal_HaarCalibration.Q=EndExactFairCouplings := rfl
  refine ⟨p,mp,ep,e,he,bank,?_,?_,?_⟩
  · intro U Z _ _ _ F mF ε
    have out := endUniversal_calibrated_prefixThreshold_iff hc ha M E F mF S T Q hE.1 p mp ep j hj U ε e he
      endUniversal_HaarCalibration
    change (_↔EndUniversalSharedQuota F E B.K e U ε endUniversal_HaarCalibration) ∧
      (_↔EndUniversalSeparateQuota F E B.K e U ε endUniversal_HaarCalibration) at out
    simpa only [EndUniversalSharedQuota,EndUniversalSeparateQuota,endUniversal_scaledQuota,endUniversal_AtQuota,
      EndUniversalHaarSharedQuota,event,one,Qeq,mul_one] using out
  · intro U Z _ _ _ F mF ε Ω _ C
    exact endUniversal_calibrated_prefixThreshold_iff hc ha M E F mF S T Q hE.1 p mp ep j hj U ε e he C
  · intro U b hb hcB fail φ mφ hφ
    exact endUniversal_existingHaarBank_failed_jump hb hcB E S T Q B e he (fun _ _=>rfl) U fail φ mφ hφ

/-- The converse uses only the indicated critical degrees and permits
any Borel class-constant score-one bank, not necessarily the canonical
prefix Haar construction. No external ordinal presentation is assumed. -/
theorem printed_endUniversal_critical_converse
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (hFwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r)
    (B : EndUniversalTestBank E.r S T Q)
    (crit : let L := (instantiatedPrintedIntervalTheorem a hc).L
      ∀ U,ResidualCut a L S T Q U<a →
      EndUniversalFixedScores (FS L (ResidualCut a L S T Q U+1)).rel E.r U B.R (fun p=>p=1) →
      Chapter1.Reduces (FS L (ResidualCut a L S T Q U+1)).rel
        (IntervalCode L (ResidualCut a L S T Q U)).rel) :
    ∃ j,EndUniversalExtremal (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j :=
  endUniversal_extremal_of_critical_unit_tests hc ha (instantiatedPrintedIntervalTheorem a hc) E.r
    S T Q hQ hFwd B crit

#print axioms printed_endUniversal_single_family
#print axioms printed_endUniversal_critical_converse
end
end InvariantsUniversality.Chapter18
