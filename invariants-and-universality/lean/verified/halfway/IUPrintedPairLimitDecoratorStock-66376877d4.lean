import IUPrintedPairLimitTraceSemanticStock
import IUPrintedPairUpperSeparatorSlotsStock
import IUPrintedPairRawSuccessorTraceStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

def printedPairUpperSeparatorEmbedding (r : Rank a) : ℕ↪ℕ :=
  ⟨printedPairUpperSeparatorSlot S r,printedPairUpperSeparatorSlot_injective S r⟩

def printedPairOriginalPath (x : Diagram D) (s : Rank a) (h : IsSuccLimit s.1) (i : ℕ) : ℕ→ℕ :=
  Eq.mp (congrArg Shape.Entry (scheduleShape_limit S s h)) (x s i)

def printedPairLimitSeparatorAt (x : Diagram D) {r : Rank a} (cs : Shape r) :
    (ℕ→cs.Entry) → ℕ→cs.Entry :=
  match cs with
  | .base _ => id
  | .limit _ _ _ => id
  | .successor p _ _ => fun z =>
    if h : IsSuccLimit p.1.1 then
      Function.extend (printedPairUpperSeparatorEmbedding S r)
        (fun i=>printedPairLimitTraceRow S p.1 (printedPairOriginalPath S x p.1 h i)) z
    else z

def printedPairLimitSeparatorAuxiliary (x z : Diagram D) : Diagram D :=
  fun r=>printedPairLimitSeparatorAt S x ((printedDiagramSpec S).shape r) (z r)

def printedPairLimitDecorated (x z : Diagram D) : Diagram D :=
  printedPairFullyMarked S x (printedPairLimitSeparatorAuxiliary S x z)

private theorem limitRoute_continuous {Z : Type v} [TopologicalSpace Z] {B : Type*} [TopologicalSpace B]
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

theorem printedPairLimitSeparatorAuxiliary_continuous :
    Continuous (fun p : Diagram D×Diagram D=>printedPairLimitSeparatorAuxiliary S p.1 p.2) := by
  apply continuous_pi
  intro r
  have h (c : Shape r) :
      Continuous (fun p : Diagram D×(ℕ→c.Entry)=>printedPairLimitSeparatorAt S p.1 c p.2) := by
    cases c with
    | base => exact continuous_snd
    | limit => exact continuous_snd
    | successor p hp pa =>
      by_cases hh : IsSuccLimit p.1.1
      · simp only [printedPairLimitSeparatorAt,dite_eq_left hh]
        refine limitRoute_continuous _ (continuous_pi fun i=>?_) continuous_snd
        exact (printedPairLimitTraceRow_continuous S p.1).comp
          ((shapeEntry_cast_continuous (scheduleShape_limit S p.1 hh)).comp
            ((continuous_apply i).comp ((continuous_apply p.1).comp continuous_fst)))
      · simp only [printedPairLimitSeparatorAt,dite_eq_right hh]
        exact continuous_snd
  exact (h _).comp (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd))

theorem printedPairLimitDecorated_continuous :
    Continuous (fun p : Diagram D×Diagram D=>printedPairLimitDecorated S p.1 p.2) :=
  (printedPairAllRankPopulation_continuous S).comp
    (continuous_fst.prodMk ((printedPairAddressForkAuxiliary_continuous S).comp
      (printedPairLimitSeparatorAuxiliary_continuous S)))

theorem printedPairLimitDecorated_separator (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (hL : IsSuccLimit p.1.1) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) (printedPairLimitDecorated S x z r (printedPairUpperSeparatorSlot S r i))=
      printedPairLimitTraceRow S p.1 (printedPairOriginalPath S x p.1 hL i) := by
  let j := printedPairUpperSeparatorSlot S r i
  have hO : ¬∃ k,printedPairAllOldSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_old S r i k hk.symm
  have hC : ¬∃ k,printedPairAllControlSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_control S r i k hk.symm
  have hF : ¬printedPairAfterZeroFork S r j := printedPairUpperSeparatorSlot_ne_fork S r i
  unfold printedPairLimitDecorated printedPairFullyMarked
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC,printedPairAddressForkAuxiliary,ite_eq_right hF]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : ℕ→c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOtherEntry c j
        (printedPairLimitSeparatorAt S x c v j)) =
        printedPairLimitTraceRow S p.1 (printedPairOriginalPath S x p.1 hL i) := by
    subst c
    simp only [printedPairPopulationOtherEntry,id_eq,printedPairLimitSeparatorAt,dite_eq_left hL]
    change Function.extend (printedPairUpperSeparatorEmbedding S r)
      (fun i=>printedPairLimitTraceRow S p.1 (printedPairOriginalPath S x p.1 hL i)) v
      (printedPairUpperSeparatorEmbedding S r i)=_
    exact (printedPairUpperSeparatorEmbedding S r).injective.extend_apply _ _ i
  exact H _ e (z r)

theorem printedPairOriginalPath_vertexEq (x y : Diagram D) (s : Rank a)
    (hL : IsSuccLimit s.1) (i j : ℕ) :
    vertexEq D x y s i j ↔
      ∀ n,vertexEq D x y (scheduleLadder L s hL n).1
        (prefixRead n (S.words s n) (printedPairOriginalPath S x s hL i))
        (prefixRead n (S.words s n) (printedPairOriginalPath S y s hL j)) := by
  rw [vertexEq_unfold]
  have H (cs : Shape s) (e : cs=.limit hL (scheduleLadder L s hL) (S.words s)) (f g : cs.Entry) :
      shapeEq cs (fun t=>vertexEq D x y t.1) f g i j ↔
        ∀ n,vertexEq D x y (scheduleLadder L s hL n).1
          (prefixRead n (S.words s n) (Eq.mp (congrArg Shape.Entry e) f))
          (prefixRead n (S.words s n) (Eq.mp (congrArg Shape.Entry e) g)) := by
    subst cs
    rfl
  exact H _ (scheduleShape_limit S s hL) _ _

/-- The actual upper separator of each old limit record has precisely
that record as its shared-neighborhood signature, even if the upper
rank is addressed. The common physical parent is a discharged fact. -/
theorem printedPairLimitDecorated_separator_trace
    (hc : Countable (Rank a)) (x y z w : Diagram D) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (hL : IsSuccLimit s.1) (hPre : Prefix D s.1 x y) (i j : ℕ) :
    PrintedRawSuccessorTrace D r s hs hlt pa e (printedPairLimitDecorated S x z)
      (printedPairLimitDecorated S y w) (printedPairUpperSeparatorSlot S r i) (printedPairUpperSeparatorSlot S r j) ↔
        vertexEq D x y s i j := by
  let p : Before r := ⟨s,hlt⟩
  let X := printedPairLimitDecorated S x z
  let Y := printedPairLimitDecorated S y w
  have hPar : (scheduleNode S r).parent=pa := by
    have E := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at E
    rw [e] at E
    exact E.symm
  have hParent : parentEq (fun t=>vertexEq D X Y t.1) pa
      (printedPairUpperSeparatorSlot S r i) (printedPairUpperSeparatorSlot S r j) := by
    cases pa with
    | none => trivial
    | some k =>
      dsimp only [parentEq]
      rw [printedPairUpperSeparatorSlot_parent S r k hPar,printedPairUpperSeparatorSlot_parent S r k hPar]
      exact ((printedPairAllRankPopulation_value_lanes S x y
        (printedPairAddressForkAuxiliary S (printedPairLimitSeparatorAuxiliary S x z))
        (printedPairAddressForkAuxiliary S (printedPairLimitSeparatorAuxiliary S y w)) k.rank.1).control _ _).mpr rfl
  unfold PrintedRawSuccessorTrace
  rw [printedPairLimitDecorated_separator S x z r p hs pa e hL i,
    printedPairLimitDecorated_separator S y w r p hs pa e hL j]
  change (parentEq (fun t=>vertexEq D X Y t.1) pa _ _ ∧
    PairOrdinaryTrace (vertexEq D X X s) (vertexEq D Y Y s) (vertexEq D X Y s)
      (printedPairLimitTraceRow S s (printedPairOriginalPath S x s hL i))
      (printedPairLimitTraceRow S s (printedPairOriginalPath S y s hL j))) ↔ _
  rw [and_iff_right hParent]
  exact (printedPairLimitTraceRow_sharedTrace S hc x y
    (printedPairLimitSeparatorAuxiliary S x z) (printedPairLimitSeparatorAuxiliary S y w) s hL hPre
    (printedPairOriginalPath S x s hL i) (printedPairOriginalPath S y s hL j)).trans
    (printedPairOriginalPath_vertexEq S x y s hL i j).symm

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitDecorated_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitDecorated_separator_trace
