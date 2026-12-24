import IUEndJointArrowPlain1871
import IUEndJointArrowPhysicalScores1871

universe u v w z f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 3300000

variable {a : Ordinal.{u}} {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
variable {Z : Type g} [MeasurableSpace Z] [StandardBorelSpace Z]
variable {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
variable [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]

/-- The physical test uses the literal translation events of the chosen
minimizing vector, with one coupling per index and strict half on the
same homogeneous reduction. The reverse implication needs just the
single shifted explicit color test, though the statement is for all. -/
theorem printed_joint_homogeneous_translation_18_7_1
    (ca : Countable (Iio a)) (ha : 0<a) (N : InstantiatedPrintedIntervalTheorem a)
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y)
    (bF : MeasurableSet {q : Z×Z | F.r q.1 q.2})
    {p : ℕ} (hp : 2≤p) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y) (U : Set J)
    (forward : Chapter1.Reduces (FS N.L a).rel E.r)
    (f : X→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,E.r x y↔ActualPrefix N a (f x) (f y))
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) N.L S T Q j)
    (minimizes : a-Chapter1.cut j U=ResidualCut a N.L S T Q U)
    (e : X→FairTape) (he : MeasurableEmbedding e) :
    let K := fun i=>jointColorActualKernel N ca f (j i)
    JointArrowAll E F p S T Q U ↔
      ∀ c : JointColorPair E.r→Fin p,JointColorValid E.r c →
        ∃ W : JointArrowWitness E F p c,
          W.TranslationScores K U e (fun q=>1/2<q) := by
  let := upgradeStandardBorel X
  let _ : Nonempty Z := ⟨hF.choose⟩
  let K := fun i=>jointColorActualKernel N ca f (j i)
  obtain ⟨mK,hK,rule,_⟩ := jointColorActualKernel_rules N ca E.r f mf red S T Q j hj
  constructor
  · intro H c hc
    obtain ⟨W,hW⟩ := H K (fun i=>(mK i).analyticSet) hK rule c hc
    exact ⟨W,(jointArrow_fixed_translation_scores_iff W K U e he mK).mp hW⟩
  · intro H
    obtain ⟨A⟩ := degreeCNF_exists (a-Chapter1.cut j U)
    let P := printedArrowTestPartition p hp A
    let c := jointShiftedColor N (Chapter1.cut_le_height hj.1 U) f red
      (⟨0,by omega⟩ : Fin p) (arrowCanonicalSymbolColor (by omega) P.part)
    have hv : JointColorValid E.r c :=
      jointShiftedColor_valid N ca (Chapter1.cut_le_height hj.1 U) f mf red _ _
    obtain ⟨W,hs⟩ := H c hv
    have hw := (jointArrow_fixed_translation_scores_iff W K U e he mK).mpr hs
    obtain ⟨pos,cl⟩ := jointArrow_from_minimizing_test N ca E F hF p hp S T Q U j hj f mf red A P W hw
    let d := ResidualCut a N.L S T Q U
    let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) N.L S T Q hQ U)
    let M := instantiatedPrintedIntervalTheorem d cd
    have hD : 0<d ∧ ∃ A : DegreeCNF d,ArrowExtensionalClassification p A F.r := by
      have hSource : 0<a-Chapter1.cut j U ∧ ∃ A : DegreeCNF (a-Chapter1.cut j U),
          ArrowExtensionalClassification p A F.r := ⟨pos,A,cl⟩
      rwa [minimizes] at hSource
    obtain ⟨hd,arr⟩ := (jointArrow_iff_placement cd M F hF bF hp).mpr hD
    exact jointArrow_of_positive ca ha N E F hF p S T Q U forward rfl cd hd M arr

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.printed_joint_homogeneous_translation_18_7_1
