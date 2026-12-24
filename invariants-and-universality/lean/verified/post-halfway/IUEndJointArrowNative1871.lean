import IUEndJointArrowPlain1871
import IUEndJointColorNativeRefinement1872

universe u v w z f g x p m t q k k₀ km
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace Topology
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

/-- Fix all literal Section 18.1 answers on one residual copy, and
then take the homogeneous reduction of F into that very copy. All
four native solution predicates persist on the original parameters. -/
theorem printed_joint_homogeneous_targets_18_7_1_with_fixed_solutions
    {a d : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a)
    (N : InstantiatedPrintedIntervalTheorem a) (cd : Countable (Iio d))
    (pos : 0<d) (M : InstantiatedPrintedIntervalTheorem d)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Z : Type g} [MeasurableSpace Z]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y) (n : ℕ)
    (arrow : JointArrowOn M F n)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J)
    (hd : d=ResidualCut a N.L S T Q U)
    (forward : Chapter1.Reduces (FS N.L a).rel E.r)
    (K : J→Setoid X) (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hK : ∀ j x y,E.r x y→(K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r))
    {R : Type x} [Countable R] (obsNative : R→U)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : R=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local E.r (endMenuLiftedFS.{u,f} M.L d).r)
    {P : Type m} [Countable P] (obsLaw : P→U) (tasks : P→LocalExperiment X E)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C→U)
    (Compact : let := upgradeStandardBorel X
      ∀ i : C,EndExactCompactField.{f,p,q} E (K (obsCompact i)))
    {Marks : Type km} (obsMark : Marks→U)
    (Event : Marks→X→Set FairTape)
    (mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈Event i p.1})
    (hEvent : ∀ i x y,(K (obsMark i)).r x y→Event i x=Event i y)
    (c : JointColorPair E.r→Fin n) (hc : JointColorValid E.r c) :
    let := upgradeStandardBorel X
    ∃ (W : JointArrowWitness E F n c) (center : X) (answer : ∀ i,A.Answer i)
      (p : ∀ j,Measure (tasks j).Space)
      (d : ∀ i,(Compact i).space (Quotient.mk (K (obsCompact i)) center) |>.carrier),
      (∀ z i,i∈U→(K i).r center (W.run z)) ∧
      (∀ i z,answer i∈A.good i (W.run z)) ∧ (∀ j,p j∈(tasks j).Q) ∧
      (∀ j z,p j (JointSection (tasks j).S (W.run z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (W.run z))) ∧
      (∀ i z v,
        (Compact i).c (Quotient.mk _ center) (W.run z) v≤(Compact i).g (Quotient.mk _ center) (W.run z) v (d i)) ∧
      ∀ i z,EndExactSameMarkedPresentation.{f,k,k₀} (Event i) (mEvent i) (W.run z) center := by
  let := upgradeStandardBorel X
  obtain ⟨before⟩ := jointColor_copy_at_residual ca ha N E forward S T Q U d hd cd pos M K hKa hK hRule
  obtain ⟨after,answer,pl,pc,hN,hQ,hL,hC,hM⟩ :=
    jointColor_fix_native_requirements_in_U cd pos M before obsNative A hLocal obsLaw tasks control
      obsCompact Compact obsMark Event mEvent hEvent
  obtain ⟨W,f,read,_⟩ := jointArrow_comp_on_copy M hF n arrow after c hc
  refine ⟨W,after.center,answer,pl,pc,?_,?_,hQ,?_,?_,?_⟩
  · intro z i hi
    rw [read z]
    exact after.joint i hi (f z)
  · intro i z
    rw [read z]
    exact hN i (f z)
  · intro j z
    rw [read z]
    exact hL j (f z)
  · intro i z
    rw [read z]
    exact hC i (f z)
  · intro i z
    rw [read z]
    exact hM i (f z)

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.printed_joint_homogeneous_targets_18_7_1_with_fixed_solutions
