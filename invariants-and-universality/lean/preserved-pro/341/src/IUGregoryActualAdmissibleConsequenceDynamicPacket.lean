import IUGregoryActualAdmissibleConsequenceMatrix
import IUGregoryActualPairedRawRegisterBlockFormation
import Mathlib.Tactic.FinCases

open Function

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

def RawPackedConsequence {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (A T : DeltaFormula 5) (omega index root witness : ℕ) (fixed : Fin 16→ℕ) : Prop :=
  ∃ used cert,ModelsSetPair (rawMem E) witness used cert ∧
    ∃ (graph members : ℕ) (values : Fin 7→ℕ),ModelsSetPair (rawMem E) cert graph members ∧
      (∀ i,rawMem E (values i) members ∧ RawRunValue (rawMem E) graph (nums i.val) (values i)) ∧
      RawConsequenceMatrix (rawMem E) A T ![omega,index,root,used] fixed values

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawConsequenceDynMatrixF (A T : DeltaFormula 5) : DeltaFormula 27 :=
  rawConsequenceMatrixF A T (Fin.castAdd 7 ∘ Fin.castAdd 16)
    (Fin.castAdd 7 ∘ Fin.natAdd 4) (Fin.natAdd 20)

theorem realize_rawConsequenceDynMatrixF {E : ℕ→ℕ→Bool} (A T : DeltaFormula 5)
    (old : Fin 4→ℕ) (fixed : Fin 16→ℕ) (values : Fin 7→ℕ) :
    (rawConsequenceDynMatrixF A T).realize (rawMem E) (Fin.append (Fin.append old fixed) values) ↔
      RawConsequenceMatrix (rawMem E) A T old fixed values := by
  have oldReads : Fin.append (Fin.append old fixed) values ∘ (Fin.castAdd 7 ∘ Fin.castAdd 16)=old := by
    funext i
    simp only [Function.comp_apply,Fin.append_left]
  have fixedReads : Fin.append (Fin.append old fixed) values ∘ (Fin.castAdd 7 ∘ Fin.natAdd 4)=fixed := by
    funext i
    simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  have valueReads : Fin.append (Fin.append old fixed) values ∘ Fin.natAdd 20=values := by
    funext i
    exact Fin.append_right _ _ i
  rw [rawConsequenceDynMatrixF,realize_rawConsequenceMatrixF,oldReads,fixedReads,valueReads]

def rawPackedConsequenceF {n : ℕ} (A T : DeltaFormula 5)
    (omega index root witness : Fin n) (fixed : Fin 16→Fin n) : DeltaFormula n :=
  bindActualPair witness fun up used cert =>
    bindPairedRawRegisterBlockF 0 7 (up omega) cert
      (Fin.append ![up omega,up index,up root,used] (up ∘ fixed)) (rawConsequenceDynMatrixF A T)

theorem realize_rawPackedConsequenceF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (A T : DeltaFormula 5) {n : ℕ} (om index root witness : Fin n)
    (fixed : Fin 16→Fin n) (v : Fin n→ℕ) (hOm : v om=omega) :
    (rawPackedConsequenceF A T om index root witness fixed).realize (rawMem E) v ↔
      RawPackedConsequence (E:=E) nums A T omega (v index) (v root) (v witness) (v ∘ fixed) := by
  unfold rawPackedConsequenceF RawPackedConsequence
  refine realize_bindActualPair_of_exactRead (rawMem E) _ _ _ _ ?_
  intro s used t cert
  let full : Fin (n+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) used) t) cert
  let up : Fin n→Fin (n+4) := fun i=>i.castSucc.castSucc.castSucc.castSucc
  let useAt : Fin (n+4) := (Fin.last (n+1)).castSucc.castSucc
  let certAt : Fin (n+4) := Fin.last (n+3)
  have omRead : full (up om)=omega := by
    simpa only [full,up,Fin.snoc_castSucc] using hOm
  have headRead : full ∘ (![up om,up index,up root,useAt] : Fin 4→Fin (n+4)) =
      (![omega,v index,v root,used] : Fin 4→ℕ) := by
    funext i
    fin_cases i <;> simp [Function.comp_apply,full,up,useAt,hOm]
  have fixedRead : full ∘ (up ∘ fixed)=v ∘ fixed := by
    funext i
    simp only [Function.comp_apply,full,up,Fin.snoc_castSucc]
  change (bindPairedRawRegisterBlockF 0 7 (up om) certAt
    (Fin.append ![up om,up index,up root,useAt] (up ∘ fixed)) (rawConsequenceDynMatrixF A T)).realize
      (rawMem E) full ↔ _
  rw [realize_bindPairedRawRegisterBlockF H ext 0 7 _ _ _ _ full omRead,
    appendSlots_read,headRead,fixedRead]
  simp only [full,certAt,Fin.snoc_last,Nat.zero_add,realize_rawConsequenceDynMatrixF]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawPackedConsequenceF
