import IUPrintedPairLimitDecoratorStock
import IUPrintedPairAddressParentRecordStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- Tag 0 and 1 distinguish a separator. The remaining fixed controls
carry the actual zero-rank real at finite binary coordinates. -/
def printedPairBaseSeparatorSignature (r : Rank a) (p : ℕ→Bool) : ℕ→Bool :=
  Function.extend (printedPairAllControlEmbedding S r)
    (fun i=>if i<2 then true else p (i-2)) (fun _=>false)

def printedPairAddressParentRecordBit (r : Rank a) (parent : Option (ParentSpec r))
    (i j : ℕ) : Prop :=
  match parent with
  | none => False
  | some _ => j=printedPairAddressParentRecordSlot S r i

/-- Ordinary-successor values read the preceding old membership on
the actual separator lane. If they also carry an address parent,
one extra bit reads the actual zero-fork parent-record slot. -/
def printedPairSuccessorSeparatorSignature (r : Rank a) (parent : Option (ParentSpec r))
    (i : ℕ) (p : ℕ→Bool) : ℕ→Bool :=
  Function.extend (printedPairUpperSeparatorEmbedding S r) p
    (fun j=>decide (j=printedPairAllControlSlot S r 0 ∨ j=printedPairAllControlSlot S r 1 ∨
      printedPairAddressParentRecordBit S r parent i j))

def printedPairAllSeparatorSignature (r : Rank a) (i : ℕ) (cs : Shape r) : cs.Entry→ℕ→Bool :=
  match cs with
  | .base _ => printedPairBaseSeparatorSignature S r
  | .successor _ _ parent => printedPairSuccessorSeparatorSignature S r parent i
  | .limit _ _ _ => printedPairLimitTraceRow S r

theorem printedPairBaseSeparatorSignature_read (r : Rank a) (p : ℕ→Bool) (i : ℕ) :
    printedPairBaseSeparatorSignature S r p (printedPairAllControlSlot S r (i+2))=p i := by
  change Function.extend (printedPairAllControlEmbedding S r) _ _
    (printedPairAllControlEmbedding S r (i+2))=_
  rw [(printedPairAllControlEmbedding S r).injective.extend_apply,ite_eq_right (by omega)]
  simp

theorem printedPairSuccessorSeparatorSignature_read (r : Rank a)
    (parent : Option (ParentSpec r)) (i j : ℕ) (p : ℕ→Bool) :
    printedPairSuccessorSeparatorSignature S r parent i p (printedPairUpperSeparatorSlot S r j)=p j :=
  (printedPairUpperSeparatorEmbedding S r).injective.extend_apply _ _ j

theorem printedPairSuccessorSeparatorSignature_parent (r : Rank a)
    (parent : ParentSpec r) (h : (scheduleNode S r).parent=some parent)
    (i : ℕ) (p : ℕ→Bool) :
    printedPairSuccessorSeparatorSignature S r (some parent) i p (printedPairAddressParentRecordSlot S r i)=true := by
  have hn : ¬∃ k,printedPairUpperSeparatorEmbedding S r k=printedPairAddressParentRecordSlot S r i := by
    rintro ⟨k,hk⟩
    have H := printedPairAddressParentRecordSlot_fork S r parent h i
    change printedPairUpperSeparatorSlot S r k=printedPairAddressParentRecordSlot S r i at hk
    exact printedPairUpperSeparatorSlot_ne_fork S r k (hk.symm ▸ H)
  unfold printedPairSuccessorSeparatorSignature
  rw [Function.extend_apply' _ _ _ hn,decide_eq_true_eq]
  exact Or.inr (Or.inr rfl)

private theorem allSignature_extend_continuous {Z : Type v} [TopologicalSpace Z] {B : Type*} [TopologicalSpace B]
    (e : ℕ↪ℕ) {f g : Z→ℕ→B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x=>Function.extend e (f x) (g x)) := by
  apply continuous_pi
  intro j
  by_cases h : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := h
    simpa only [e.injective.extend_apply,Function.comp_def] using
      (continuous_apply (A:=fun _ : ℕ=>B) i).comp hf
  · simpa only [Function.extend_apply' _ _ _ h,Function.comp_def] using
      (continuous_apply (A:=fun _ : ℕ=>B) j).comp hg

theorem printedPairAllSeparatorSignature_continuous (r : Rank a) (i : ℕ) (cs : Shape r) :
    Continuous (printedPairAllSeparatorSignature S r i cs) := by
  cases cs with
  | base =>
    change Continuous (fun p : ℕ→Bool => Function.extend (printedPairAllControlEmbedding S r)
      (fun j=>if j<2 then true else p (j-2)) (fun _=>false))
    apply allSignature_extend_continuous
    · apply continuous_pi
      intro i
      by_cases h : i<2
      · simp only [ite_eq_left h]
        exact continuous_const
      · simp only [ite_eq_right h]
        exact continuous_apply (i-2)
    · exact continuous_const
  | successor p hs pa =>
    change Continuous (fun v : ℕ→Bool => Function.extend (printedPairUpperSeparatorEmbedding S r)
      v (fun j=>decide (j=printedPairAllControlSlot S r 0 ∨
        j=printedPairAllControlSlot S r 1 ∨ printedPairAddressParentRecordBit S r pa i j)))
    exact allSignature_extend_continuous _ continuous_id continuous_const
  | limit => exact printedPairLimitTraceRow_continuous S r

def printedPairAllSepPayload (x : Diagram D) {r : Rank a} (cs : Shape r) :
    (ℕ→cs.Entry)→ℕ→cs.Entry :=
  match cs with
  | .base _ => id
  | .limit _ _ _ => id
  | .successor p _ _ => fun z =>
      Function.extend (printedPairUpperSeparatorEmbedding S r)
        (fun i=>printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1) (x p.1 i)) z

def printedPairAllSepAuxiliary (x z : Diagram D) : Diagram D :=
  fun r=>printedPairAllSepPayload S x ((printedDiagramSpec S).shape r) (z r)

/-- Physical separator rows at every genuine successor. Their old
value, optional address parent, and limit path components are the
literal scheduled readouts, not externally supplied promises.
Unreserved filler payloads only are still left to the caller. -/
def printedPairSeparatorDecorated (x z : Diagram D) : Diagram D :=
  printedPairFullyMarked S x (printedPairAllSepAuxiliary S x z)

theorem printedPairAllSepAuxiliary_continuous :
    Continuous (fun q : Diagram D×Diagram D=>printedPairAllSepAuxiliary S q.1 q.2) := by
  apply continuous_pi
  intro r
  have h (c : Shape r) :
      Continuous (fun q : Diagram D×(ℕ→c.Entry)=>printedPairAllSepPayload S q.1 c q.2) := by
    cases c with
    | base => exact continuous_snd
    | limit => exact continuous_snd
    | successor p hp pa =>
      change Continuous (fun q : Diagram D×(ℕ→ℕ→Bool) =>
        Function.extend (printedPairUpperSeparatorEmbedding S r)
          (fun i=>printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1)
            (q.1 p.1 i)) q.2)
      refine allSignature_extend_continuous (B:=ℕ→Bool) _ (continuous_pi fun i=>?_) continuous_snd
      exact (printedPairAllSeparatorSignature_continuous S p.1 i _).comp
        ((continuous_apply i).comp ((continuous_apply p.1).comp continuous_fst))
  exact (h _).comp (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd))

theorem printedPairSeparatorDecorated_continuous :
    Continuous (fun q : Diagram D×Diagram D=>printedPairSeparatorDecorated S q.1 q.2) :=
  (printedPairAllRankPopulation_continuous S).comp
    (continuous_fst.prodMk ((printedPairAddressForkAuxiliary_continuous S).comp
      (printedPairAllSepAuxiliary_continuous S)))

theorem printedPairSeparatorDecorated_read (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e)
      (printedPairSeparatorDecorated S x z r (printedPairUpperSeparatorSlot S r i))=
      printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1) (x p.1 i) := by
  let j := printedPairUpperSeparatorSlot S r i
  have hO : ¬∃ k,printedPairAllOldSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_old S r i k hk.symm
  have hC : ¬∃ k,printedPairAllControlSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_control S r i k hk.symm
  have hF : ¬printedPairAfterZeroFork S r j := printedPairUpperSeparatorSlot_ne_fork S r i
  unfold printedPairSeparatorDecorated printedPairFullyMarked
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC,printedPairAddressForkAuxiliary,ite_eq_right hF]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : ℕ→c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOtherEntry c j
        (printedPairAllSepPayload S x c v j)) =
          printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1) (x p.1 i) := by
    subst c
    simp only [printedPairPopulationOtherEntry,id_eq,printedPairAllSepPayload]
    rw [show j=(printedPairUpperSeparatorEmbedding S r) i from rfl,
      (printedPairUpperSeparatorEmbedding S r).injective.extend_apply]
    rfl
    /-change Function.extend (printedPairUpperSeparatorEmbedding S r) _ v
      (printedPairUpperSeparatorEmbedding S r i)=_
    exact (printedPairUpperSeparatorEmbedding S r).injective.extend_apply _ _ i-/
  exact H _ e (z r)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairSeparatorDecorated_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairSeparatorDecorated_read
