import IUGregoryActualRawDoubleNamedSlotOmegaGraph
import IUGregoryActualTypedMarkedWholeValidator
import IUGregoryActualElementarityBoundedGraphPairsRead
import IUGregoryActualElementarityLogicShellRead
import IUGregoryActualElementarityLeafNativeReads
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def atRawFields4 {m : ℕ} (q : DeltaFormula 4) (a b c d : Fin m) : DeltaFormula m :=
  q.relabelSlots ![a,b,c,d]

theorem realize_atRawFields4 {D : Type u} (R : D→D→Prop) {m : ℕ} (q : DeltaFormula 4)
    (a b c d : Fin m) (t : Fin m→D) :
    (atRawFields4 q a b c d).realize R t ↔ q.realize R ![t a,t b,t c,t d] := by
  rw [atRawFields4,realize_relabelSlots]
  have e : t ∘ (![a,b,c,d] : Fin 4→Fin m) = ![t a,t b,t c,t d] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

def atRawFields10 {m : ℕ} (q : DeltaFormula 10) (a b c d e f g h i j : Fin m) : DeltaFormula m :=
  q.relabelSlots ![a,b,c,d,e,f,g,h,i,j]

theorem realize_atRawFields10 {D : Type u} (R : D→D→Prop) {m : ℕ} (q : DeltaFormula 10)
    (a b c d e f g h i j : Fin m) (t : Fin m→D) :
    (atRawFields10 q a b c d e f g h i j).realize R t ↔ q.realize R ![t a,t b,t c,t d,t e,t f,t g,t h,t i,t j] := by
  rw [atRawFields10,realize_relabelSlots]
  have r : t ∘ (![a,b,c,d,e,f,g,h,i,j] : Fin 10→Fin m) = ![t a,t b,t c,t d,t e,t f,t g,t h,t i,t j] := by
    funext i
    fin_cases i <;> rfl
  rw [r]

/-- One native matrix for the physical formula in the printed
full elementarity seed. The first seven fields are actual omega
and its digits; width n, closed output, and all information after
that are data, not assumed semantic predicates. -/
def actualElementarityRegisterF : DeltaFormula 36 :=
  (atRawFields4 actualTypedMarkedWitnessF 0 7 9 10).and
    ((rawNatAddF 0 7 7 11 13).and
    ((actualNumeralSuccessorF 11 12).and
    ((actualPair 14 0 7).and
    ((atRawFields4 (rawRunResultF fixedLowerRewriteInstructionF) 0 9 15 16).and
    ((atRawFields4 upperFormulaWitnessF 14 9 17 18).and
    ((rawDoubleNamedSlotOmegaGraphF true 0 7 19 20).and
    ((actualPair 21 0 19).and
    ((atRawFields4 (rawRunResultF freshMappedSyntaxInstructionF) 21 15 22 23).and
    ((rawDoubleNamedSlotOmegaGraphF false 0 7 24 25).and
    ((actualPair 26 0 24).and
    ((atRawFields4 (rawRunResultF freshMappedSyntaxInstructionF) 26 17 27 28).and
    ((atRawFields10 (rawActualGraphPairsF 0 1 2 3 4 5 6 7 8 9) 0 1 2 3 4 6 7 11 29 30).and
    ((rawElementarityLogicShellF 2 4 29 22 27 31 32 33 34).and
    ((rawFiniteUniversalTraceF 1 11 12 2 3 31 8 35)))))))))))))))

end DeltaFormula

theorem doubleNamedSlot_left_zero (n : ℕ) : doubleNamedSlot true n 0 = Fin.castAdd n := by
  funext i
  apply Fin.ext
  rw [doubleNamedSlot_val,if_pos ⟨rfl,i.isLt⟩]
  rfl

theorem doubleNamedSlot_right_zero (n : ℕ) : doubleNamedSlot false n 0 = Fin.natAdd n := by
  funext i
  apply Fin.ext
  simp [doubleNamedSlot_val,Nat.add_comm]

end InvariantsUniversality.GregoryFragment
