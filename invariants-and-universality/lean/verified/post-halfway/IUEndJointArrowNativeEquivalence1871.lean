import IUEndJointArrowNative1871

universe u v w z f g x p m t q k k₀ l
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace Topology
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

variable {d : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem d)
variable {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
variable (E : Setoid X) {J : Type v} (K : J→Setoid X) (U : Set J)

structure JointArrowNativeTests where
  Native : Type x
  nativeCount : Countable Native
  nativeIndex : Native→U
  problem : Chapter1.Common.Problem.{x,f,f,p}
    (fun _ : Native=>X) (fun i=>(K (nativeIndex i)).r) (fun _=>id)
  localTest : problem.Local E.r (endMenuLiftedFS.{u,f} M.L d).r
  Law : Type m
  lawCount : Countable Law
  lawIndex : Law→U
  experiment : Law→LocalExperiment.{f,l} X E
  control : ∀ j y,∃ μ : Measure (experiment j).Space,IsFiniteMeasure μ ∧
    ∀ x,(K (lawIndex j)).r x y→
      let R := JointSection (experiment j).S x
      let C := {q : (experiment j).Q // q.val.restrict R≪μ}
      Nonempty C ∧ (⨆ q : (experiment j).Q,q.val R)=(⨆ q : C,q.val.val R)
  Compact : Type t
  compactCount : Countable Compact
  compactIndex : Compact→U
  quota : let := upgradeStandardBorel X
    ∀ i : Compact,EndExactCompactField.{f,p,q} E (K (compactIndex i))
  Marks : Type k
  markIndex : Marks→U
  event : Marks→X→Set FairTape
  mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈event i p.1}
  markClass : ∀ i x y,(K (markIndex i)).r x y→event i x=event i y

def JointArrowNativeTests.empty : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l} M E K U where
  Native := PEmpty
  nativeCount := inferInstance
  nativeIndex i := i.elim
  problem := {
    Answer := fun _=>PUnit
    carrier := fun i=>i.elim
    ms := fun i=>i.elim
    std := fun i=>i.elim
    good := fun i=>i.elim
    nonempty := fun i=>i.elim
    eligible := fun i=>i.elim }
  localTest i := i.elim
  Law := PEmpty
  lawCount := inferInstance
  lawIndex i := i.elim
  experiment i := i.elim
  control i := i.elim
  Compact := PEmpty
  compactCount := inferInstance
  compactIndex i := i.elim
  quota i := i.elim
  Marks := PEmpty
  markIndex i := i.elim
  event i := i.elim
  mEvent i := i.elim
  markClass i := i.elim

variable {M E K U} {Z : Type g} [MeasurableSpace Z] {F : Setoid Z} {n : ℕ}
variable {c : JointColorPair E.r→Fin n}

def JointArrowNativeTests.FixedOn (D : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l} M E K U)
    (W : JointArrowWitness E F n c) : Prop :=
  let := upgradeStandardBorel X
  ∃ (center : X) (answer : ∀ i,D.problem.Answer i)
    (p : ∀ j,Measure (D.experiment j).Space)
    (d : ∀ i,(D.quota i).space (Quotient.mk (K (D.compactIndex i)) center) |>.carrier),
    (∀ z i,i∈U→(K i).r center (W.run z)) ∧
    (∀ i z,answer i∈D.problem.good i (W.run z)) ∧ (∀ j,p j∈(D.experiment j).Q) ∧
    (∀ j z,p j (JointSection (D.experiment j).S (W.run z))=
      ⨆ q : (D.experiment j).Q,q.val (JointSection (D.experiment j).S (W.run z))) ∧
    (∀ i z v,
      (D.quota i).c (Quotient.mk _ center) (W.run z) v≤(D.quota i).g (Quotient.mk _ center) (W.run z) v (d i)) ∧
    ∀ i z,EndExactSameMarkedPresentation.{f,k,k₀} (D.event i) (D.mEvent i) (W.run z) center

/-- Adding every permitted fixed solution requirement is equivalent
to the unstrengthened test, at the positive residual height. -/
theorem printed_joint_homogeneous_fixed_native_equivalence_18_7_1
    {a : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a)
    (N : InstantiatedPrintedIntervalTheorem a)
    [Countable J] [StandardBorelSpace Z]
    (hF : ∃ x y,¬F.r x y)
    (bF : MeasurableSet {p : Z×Z | F.r p.1 p.2}) (hn : 2≤n)
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (U : Set J) (hpos : 0<ResidualCut a N.L S T Q U)
    (hE : Chapter1.Reduces (FS N.L a).rel E.r ∧ Chapter1.Reduces E.r (FS N.L a).rel) :
    let d := ResidualCut a N.L S T Q U
    let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) N.L S T Q hQ U)
    let M := instantiatedPrintedIntervalTheorem d cd
    JointArrowAll E F n S T Q U ↔
      ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
        (∀ j x y,E.r x y→(K j).r x y) →
        Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
        ∀ (c : JointColorPair E.r→Fin n),JointColorValid E.r c →
          ∀ D : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l} M E K U,
            ∃ W : JointArrowWitness E F n c,D.FixedOn W := by
  let d := ResidualCut a N.L S T Q U
  let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) N.L S T Q hQ U)
  let M := instantiatedPrintedIntervalTheorem d cd
  constructor
  · intro H K hKa hK rule c hc D
    let _ := D.nativeCount
    let _ := D.lawCount
    let _ := D.compactCount
    have h := (printed_joint_homogeneous_targets_18_7_1 ca ha N E F hF bF hn S T Q hQ U hE).1.mp H
    obtain ⟨W,center,answer,law,quota,good⟩ := printed_joint_homogeneous_targets_18_7_1_with_fixed_solutions
      ca ha N cd hpos M E F hF n h.2 S T Q U rfl hE.1 K hKa hK rule
      D.nativeIndex D.problem D.localTest D.lawIndex D.experiment D.control
      D.compactIndex D.quota D.markIndex D.event D.mEvent D.markClass c hc
    exact ⟨W,center,answer,law,quota,good⟩
  · intro H K hKa hK rule c hc
    obtain ⟨W,center,_,_,_,hW,_⟩ := H K hKa hK rule c hc (JointArrowNativeTests.empty M E K U)
    exact ⟨W,center,hW⟩

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.printed_joint_homogeneous_fixed_native_equivalence_18_7_1
