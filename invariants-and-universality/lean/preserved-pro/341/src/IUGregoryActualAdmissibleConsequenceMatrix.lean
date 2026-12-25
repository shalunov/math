import IUGregoryActualAdmissibleConsequenceSignedRoot
import IUGregoryActualAdmissibleIndexedSupportReplay
import IUGregoryActualTypedMarkedWholeValidator
import Mathlib.Tactic.FinCases

open Function
universe matrixD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- Old: omega, actual index, source root, and the selected support.
Fixed: the eleven two-seed leading registers, target parameter,
target width and assignment, positive goal assignment and width.
Values: actual mark witness, shifted root, actual shift run,
negative context and row, occurrence, actual supported proof. -/
def RawConsequenceMatrix {D : Type matrixD} (R : D→D→Prop) (base target : DeltaFormula 5)
    (old : Fin 4→D) (fixed : Fin 16→D) (values : Fin 7→D) : Prop :=
  DeltaFormula.actualTypedMarkedWitnessF.realize R ![old 0,fixed 15,old 2,values 0] ∧
  (DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF).realize R
    ![old 0,old 2,values 1,values 2] ∧
  (∀ x,R x (values 3)↔x=values 4) ∧
  ModelsSetPair R (values 4) (fixed 6) (values 5) ∧
  ModelsSetPair R (values 5) (values 1) (fixed 14) ∧
  (∃ rest,ModelsSetPair R (values 6) (old 3) rest) ∧
  RawSupportedIndexedProof R base target (fixed ∘ Fin.castAdd 5)
    (old 1) (fixed 11) (fixed 12) (fixed 13) (values 3) (values 6)

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawConsequenceMatrixF {n : ℕ} (base target : DeltaFormula 5)
    (old : Fin 4→Fin n) (fixed : Fin 16→Fin n) (values : Fin 7→Fin n) : DeltaFormula n :=
  (actualTypedMarkedWitnessF.relabelSlots ![old 0,fixed 15,old 2,values 0]).and
  (((rawRunResultF fixedLowerRewriteInstructionF).relabelSlots ![old 0,old 2,values 1,values 2]).and
  ((rawOneMemberF (values 3) (values 4)).and
  ((actualPair (values 4) (fixed 6) (values 5)).and
  ((actualPair (values 5) (values 1) (fixed 14)).and
  ((rawProofConclusionIsF (old 3) (values 6)).and
  (rawSupportedIndexedProofF base target (fixed ∘ Fin.castAdd 5)
    (old 1) (fixed 11) (fixed 12) (fixed 13) (values 3) (values 6)))))))

theorem realize_rawConsequenceMatrixF {D : Type matrixD} (R : D→D→Prop) (base target : DeltaFormula 5)
    {n : ℕ} (old : Fin 4→Fin n) (fixed : Fin 16→Fin n) (values : Fin 7→Fin n) (v : Fin n→D) :
    (rawConsequenceMatrixF base target old fixed values).realize R v ↔
      RawConsequenceMatrix R base target (v ∘ old) (v ∘ fixed) (v ∘ values) := by
  have marked : v ∘ (![old 0,fixed 15,old 2,values 0] : Fin 4→Fin n) =
      (![v (old 0),v (fixed 15),v (old 2),v (values 0)] : Fin 4→D) := by
    funext i
    fin_cases i <;> rfl
  have shifted : v ∘ (![old 0,old 2,values 1,values 2] : Fin 4→Fin n) =
      (![v (old 0),v (old 2),v (values 1),v (values 2)] : Fin 4→D) := by
    funext i
    fin_cases i <;> rfl
  simp only [rawConsequenceMatrixF,RawConsequenceMatrix,DeltaFormula.realize,
    realize_relabelSlots,marked,shifted,realize_rawOneMemberF,realize_actualPair,
    realize_rawProofConclusionIsF,realize_rawSupportedIndexedProofF,Function.comp_apply] <;> rfl

/-- A concatenation of two old register frames is just one fixed
list of addresses, without a second interpretation of a named tuple. -/
theorem appendSlots_read {D : Type matrixD} {n a b : ℕ}
    (v : Fin n→D) (left : Fin a→Fin n) (right : Fin b→Fin n) :
    v ∘ Fin.append left right = Fin.append (v ∘ left) (v ∘ right) := by
  funext i
  refine Fin.addCases (m:=a) (n:=b)
    (motive:=fun i => (v ∘ Fin.append left right) i = Fin.append (v ∘ left) (v ∘ right) i)
    (fun j : Fin a=>?_) (fun j : Fin b=>?_) i <;>
    simp only [Function.comp_apply,Fin.append_left,Fin.append_right]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawConsequenceMatrixF
