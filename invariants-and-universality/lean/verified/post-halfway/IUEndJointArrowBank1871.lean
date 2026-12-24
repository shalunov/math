import IUEndJointArrowTranslation1871

universe u v w z f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 4200000

/-- The bank is physically realized by one minimizing raw prefix
vector and one Borel real coding of E's domain, before choosing F or
its finite palette. In particular every section has an actual unit
coupling, and the tests are jointly Borel. -/
theorem printed_joint_homogeneous_one_translation_bank_18_7_1
    {a : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a) (N : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y) (U : Set J)
    (hE : Chapter1.Reduces (FS N.L a).rel E.r ∧ Chapter1.Reduces E.r (FS N.L a).rel) :
    ∃ (K : J→Setoid X) (R : J→X→Set (FairTape×FairTape))
      (j : J→Ordinal.{u}) (f : X→ActualDiagram N) (e : X→FairTape),
      CutAdmissible (a:=a) N.L S T Q j ∧ a-Chapter1.cut j U=ResidualCut a N.L S T Q U ∧
      Measurable f ∧ (∀ x y,E.r x y↔ActualPrefix N a (f x) (f y)) ∧
      MeasurableEmbedding e ∧ (∀ i,K i=jointColorActualKernel N ca f (j i)) ∧
      (∀ i x,R i x=endMenuHaarEvent (K i) e x) ∧
      (∀ i,MeasurableSet {p : X×(FairTape×FairTape) | p.2∈R i p.1}) ∧
      (∀ i x,∃ law∈EndExactFairCouplings,law (R i x)=1) ∧
      ∀ (Z : Type g) [MeasurableSpace Z] [StandardBorelSpace Z]
        (F : Setoid Z) (_hF : ∃ x y,¬F.r x y)
        (_bF : MeasurableSet {q : Z×Z | F.r q.1 q.2}) (p : ℕ),2≤p →
        (JointArrowAll E F p S T Q U ↔
          ∀ c : JointColorPair E.r→Fin p,JointColorValid E.r c →
            ∃ W : JointArrowWitness E F p c,
              ∀ i∈U,∃ law∈EndExactFairCouplings,∀ z,1/2<law (R i (W.run z))) := by
  let := upgradeStandardBorel X
  obtain ⟨j,hj,hmin⟩ := Chapter1.minResidual_attained
    ⟨fun _=>0,cutAdmissible_zero (a:=a) N.L S T Q hQ⟩ a U
  obtain ⟨f,mf,red⟩ := hE.2.trans (N.initial a ha le_rfl).1
  obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
  let K := fun i=>jointColorActualKernel N ca f (j i)
  let R := fun i=>endMenuHaarEvent (K i) e
  obtain ⟨mK,_,_,_⟩ := jointColorActualKernel_rules N ca E.r f mf red S T Q j hj
  refine ⟨K,R,j,f,e,hj,hmin,mf,red,he,fun _=>rfl,fun _ _=>rfl,?_,?_,?_⟩
  · exact fun i=>endMenu_Haar_jointly_Borel (K i) e he (mK i)
  · intro i x
    exact ⟨endMenuHaarLaw (e x),endMenuHaarLaw_marginals (e x),
      endMenuHaarLaw_optimal (K i) e he (mK i) x x ((K i).refl x)⟩
  · intro Z _ _ F hF bF p hp
    exact printed_joint_homogeneous_translation_18_7_1 ca ha N E F hF bF hp S T Q hQ U
      hE.1 f mf red j hj hmin e he

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.printed_joint_homogeneous_one_translation_bank_18_7_1
