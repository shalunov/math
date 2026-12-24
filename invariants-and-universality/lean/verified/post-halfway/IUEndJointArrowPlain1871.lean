import IUEndJointArrowCore1871

universe u v w z f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3600000

variable {a : Ordinal.{u}} {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
variable {Z : Type g} [MeasurableSpace Z] [StandardBorelSpace Z]
variable {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]

theorem jointArrow_iff_placement {d : Ordinal.{u}} (cd : Countable (Rank d))
    (M : InstantiatedPrintedIntervalTheorem d) (F : Setoid Z) (hF : ∃ x y,¬F.r x y)
    (bF : MeasurableSet {q : Z×Z | F.r q.1 q.2}) {p : ℕ} (hp : 2≤p) :
    (0<d ∧ JointArrowOn M F p) ↔
      (0<d ∧ ∃ A : DegreeCNF d,ArrowExtensionalClassification p A F.r) := by
  let _ : Countable (Rank d) := cd
  let _ : Nonempty Z := ⟨hF.choose⟩
  constructor
  · rintro ⟨pos,h⟩
    obtain ⟨A⟩ := degreeCNF_exists d
    have hEq := (printed_homogeneous_targets_extensional_4_5_10 p A F.r M hp F.iseqv bF pos).1
    exact ⟨pos,A,hEq.mp h⟩
  · rintro ⟨pos,A,h⟩
    have hEq := (printed_homogeneous_targets_extensional_4_5_10 p A F.r M hp F.iseqv bF pos).1
    exact ⟨pos,hEq.mpr h⟩

theorem jointArrowAll_necessity
    (ca : Countable (Iio a)) (ha : 0<a) (N : InstantiatedPrintedIntervalTheorem a)
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y)
    {p : ℕ} (hp : 2≤p) [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) (U : Set J)
    (back : Chapter1.Reduces E.r (FS N.L a).rel)
    (all : JointArrowAll E F p S T Q U) :
    let d := ResidualCut a N.L S T Q U
    0<d ∧ ∃ A : DegreeCNF d,ArrowExtensionalClassification p A F.r := by
  let := upgradeStandardBorel X
  obtain ⟨j,hj,hm⟩ := Chapter1.minResidual_attained
    ⟨fun _=>0,cutAdmissible_zero (a:=a) N.L S T Q hQ⟩ a U
  obtain ⟨f,mf,red⟩ := back.trans (N.initial a ha le_rfl).1
  let K := fun i=>jointColorActualKernel N ca f (j i)
  obtain ⟨mK,hK,hRule,_⟩ := jointColorActualKernel_rules N ca E.r f mf red S T Q j hj
  obtain ⟨A⟩ := degreeCNF_exists (a-Chapter1.cut j U)
  let P := printedArrowTestPartition p hp A
  let c := jointShiftedColor N (Chapter1.cut_le_height hj.1 U) f red
    (⟨0,by omega⟩ : Fin p) (arrowCanonicalSymbolColor (by omega) P.part)
  have hv : JointColorValid E.r c :=
    jointShiftedColor_valid N ca (Chapter1.cut_le_height hj.1 U) f mf red _ _
  obtain ⟨W,hW⟩ := all K (fun i=>(mK i).analyticSet) hK hRule c hv
  have hh : 0<a-Chapter1.cut j U ∧ ∃ A : DegreeCNF (a-Chapter1.cut j U),
      ArrowExtensionalClassification p A F.r := by
    obtain ⟨hpos,hclass⟩ := jointArrow_from_minimizing_test N ca E F hF p hp S T Q U j hj f mf red A P W hW
    exact ⟨hpos,A,hclass⟩
  change a-Chapter1.cut j U=ResidualCut a N.L S T Q U at hm
  rwa [hm] at hh

/-- 18.7.1, end:finitepairs: the three exact assertions, on arbitrary
standard Borel E and F, with both real reductions and the ordinal
minimum taken over all admissible cut vectors. -/
theorem printed_joint_homogeneous_targets_18_7_1
    (ca : Countable (Iio a)) (ha : 0<a) (N : InstantiatedPrintedIntervalTheorem a)
    [Countable J] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y)
    (bF : MeasurableSet {q : Z×Z | F.r q.1 q.2})
    {p : ℕ} (hp : 2≤p) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y) (U : Set J)
    (hE : Chapter1.Reduces (FS N.L a).rel E.r ∧ Chapter1.Reduces E.r (FS N.L a).rel) :
    let d := ResidualCut a N.L S T Q U
    let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) N.L S T Q hQ U)
    let M := instantiatedPrintedIntervalTheorem d cd
    (JointArrowAll E F p S T Q U ↔ (0<d ∧ JointArrowOn M F p)) ∧
    (JointArrowAll E F p S T Q U ↔
      (0<d ∧ ∃ A : DegreeCNF d,ArrowExtensionalClassification p A F.r)) := by
  let d := ResidualCut a N.L S T Q U
  let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) N.L S T Q hQ U)
  let M := instantiatedPrintedIntervalTheorem d cd
  have h23 := jointArrow_iff_placement cd M F hF bF hp
  have h13 := jointArrowAll_necessity ca ha N E F hF hp S T Q hQ U hE.2
  have h21 : (0<d ∧ JointArrowOn M F p)→JointArrowAll E F p S T Q U :=
    fun ⟨pos,arr⟩=>jointArrow_of_positive ca ha N E F hF p S T Q U hE.1 rfl cd pos M arr
  have h12 := Iff.intro (fun h=>h23.mpr (h13 h)) h21
  exact ⟨h12,h12.trans h23⟩

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.printed_joint_homogeneous_targets_18_7_1
