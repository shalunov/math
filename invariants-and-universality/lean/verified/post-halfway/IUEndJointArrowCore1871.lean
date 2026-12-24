import IUEndJointArrowWitness1871
import IUEndJointArrowTailCompression1871
import IUPrintedArrowExtensionalScopeStock

universe u v w z f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory MeasurableSpace
open Chapter4 Chapter4.Interval Chapter4.Interval.ErasureNames Chapter4.Interval.DegreeOrdinal
open Chapter4.FiberTests
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3750000

variable {a : Ordinal.{u}} {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
variable {Z : Type g} [MeasurableSpace Z] [StandardBorelSpace Z]
variable {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]

def JointArrowAll (E : Setoid X) (F : Setoid Z) (p : ℕ)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J) : Prop :=
  ∀ (K : J→Setoid X), (∀ i,AnalyticBorelGraph (K i).r) →
    (∀ i x y,E.r x y→(K i).r x y) → Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) →
    ∀ c : JointColorPair E.r→Fin p,JointColorValid E.r c →
      ∃ R : JointArrowWitness E F p c,R.InClass K U

omit [StandardBorelSpace Z] in
theorem jointArrow_of_positive {b : Ordinal.{u}}
    (ca : Countable (Iio a)) (ha : 0<a) (N : InstantiatedPrintedIntervalTheorem a)
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y) (p : ℕ)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J)
    [Countable J] [∀ i,Nonempty (Y i)]
    (forward : Chapter1.Reduces (FS N.L a).rel E.r)
    (hb : b=ResidualCut a N.L S T Q U) (cb : Countable (Iio b)) (pos : 0<b)
    (M : InstantiatedPrintedIntervalTheorem b) (hA : JointArrowOn M F p) :
    JointArrowAll E F p S T Q U := by
  intro K hKa coarser rule c hc
  obtain ⟨P⟩ := jointColor_copy_at_residual ca ha N E forward S T Q U b hb cb pos M K hKa coarser rule
  obtain ⟨W,_,_,hW⟩ := jointArrow_comp_on_copy M hF p hA P c hc
  exact ⟨W,hW⟩

theorem jointArrow_from_minimizing_test
    (N : InstantiatedPrintedIntervalTheorem a) (ca : Countable (Rank a))
    (E : Setoid X) (F : Setoid Z) (hF : ∃ x y,¬F.r x y)
    (p : ℕ) (hp : 2≤p)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J)
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) N.L S T Q j)
    (f : X→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,E.r x y↔ActualPrefix N a (f x) (f y))
    (A : DegreeCNF (a-Chapter1.cut j U)) (P : ArrowRankPartition p A)
    (W : JointArrowWitness E F p (jointShiftedColor N (Chapter1.cut_le_height hj.1 U) f red
      (⟨0,by omega⟩ : Fin p) (arrowCanonicalSymbolColor (by omega) P.part)))
    (hW : W.InClass (fun i=>jointColorActualKernel N ca f (j i)) U) :
    0<a-Chapter1.cut j U ∧ ArrowExtensionalClassification p A F.r := by
  let := upgradeStandardBorel X
  let _ : Countable (Rank a) := ca
  let cut := Chapter1.cut j U
  let hu : cut≤a := Chapter1.cut_le_height hj.1 U
  let K := fun i=>jointColorActualKernel N ca f (j i)
  have bank := jointColorActualKernel_rules N ca E.r f mf red S T Q j hj
  obtain ⟨center,hcenter⟩ := hW
  have same (x y : Z) : ActualPrefix N cut (f (W.run x)) (f (W.run y)) :=
    (bank.2.2.2 U _ _).mp (fun i hi=>
      (K i).trans ((K i).symm (hcenter x i hi)) (hcenter y i hi))
  have pos : 0<a-cut := by
    by_contra! hle
    have zero : a-cut=0 := le_antisymm hle zero_le
    have eq : cut=a := by
      have h := Ordinal.add_sub_cancel_of_le hu
      rwa [zero,add_zero] at h
    obtain ⟨x,y,hxy⟩ := hF
    exact hxy ((W.red x y).mpr ((red _ _).mpr (eq ▸ same x y)))
  have hmono (q : PrintedInequivalentPair (printedDiagramSpec N.schedule))
      (hx : q.1.1∈range (f∘W.run)) (hy : q.1.2∈range (f∘W.run)) :
      jointArrowTest hu N (by omega) P.part q=W.color := by
    obtain ⟨x,ex⟩ := hx
    obtain ⟨y,ey⟩ := hy
    have hFxy : ¬F.r x y := fun h=>q.2 (ex ▸ ey ▸ (red _ _).mp ((W.red x y).mp h))
    have e : printedReductionPair N E.r f red (jointColorPairMap W.run W.red ⟨(x,y),hFxy⟩)=q :=
      Subtype.ext (Prod.ext ex ey)
    have h := W.mono ⟨(x,y),hFxy⟩
    change jointArrowTest hu N (by omega) P.part
      (printedReductionPair N E.r f red (jointColorPairMap W.run W.red ⟨(x,y),hFxy⟩))=W.color at h
    rwa [e] at h
  have raw := jointArrow_classification_of_fixed_prefix_test hu N hp A pos P F.r (f∘W.run)
    (mf.comp W.borel) (fun x y=>(W.red x y).trans (red _ _)) same W.color hmono
  have hk : Countable (Rank (a-cut)) := (jointTailRank_strictMono hu).injective.countable
  exact ⟨pos,(arrowExtensionalClassification_iff p A F.r hk (by omega)).mpr raw⟩

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrow_from_minimizing_test
