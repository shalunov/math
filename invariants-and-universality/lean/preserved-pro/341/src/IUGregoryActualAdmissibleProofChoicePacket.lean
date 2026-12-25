import IUGregoryActualAdmissibleCertificateRootRead
import IUGregoryActualRawSignedStructuralSplit

open Function
universe choiceD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- A checked proof for one actual child of a false conjunction.
The evidence triple is stored as `⟨root, ⟨envelope, selected⟩⟩`.
The selected occurrence has the same literal assignment packet as
the original parent, and the proved earlier sequent can be a weakening
of the original context plus the selected sign. -/
def RawProofAtChoice {D : Type choiceD} (R : D→D→Prop)
    (rule : D→D→D→Prop) (ctx sign args index evidence : D) : Prop :=
  ∃ root tail envelope selected earlier payload,
    ModelsSetPair R evidence root tail ∧ ModelsSetPair R tail envelope selected ∧
    ModelsSetPair R selected index args ∧ R root envelope ∧
    RawProofEnvelope R rule envelope ∧ ModelsSetPair R root earlier payload ∧
    ∀ row,R row earlier→R row ctx ∨ ModelsSetPair R row sign selected

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawProofChosenContextF {n : ℕ} (ctx sign selected root : Fin n) : DeltaFormula n :=
  bindActualPair root fun up earlier _=>rawSignedCaseExtensionF (up ctx) (up sign) (up selected) earlier

theorem realize_rawProofChosenContextF {D : Type choiceD} (R : D→D→Prop)
    {n : ℕ} (ctx sign selected root : Fin n) (v : Fin n→D) :
    (rawProofChosenContextF ctx sign selected root).realize R v ↔
      ∃ earlier payload,ModelsSetPair R (v root) earlier payload ∧
        ∀ row,R row earlier→R row (v ctx) ∨ ModelsSetPair R row (v sign) (v selected) := by
  unfold rawProofChosenContextF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a earlier b payload
  simp only [realize_rawSignedCaseExtensionF,Fin.snoc_castSucc,Fin.snoc_last]

def rawProofAtChoiceTailF {m n : ℕ} (q : DeltaFormula (m+3))
    (old : Fin m→Fin n) (ctx sign args index root tail : Fin n) : DeltaFormula n :=
  bindActualPair tail fun up envelope selected =>
    (actualPair selected (up index) (up args)).and
      ((rawCheckedProofEnvelopeF q (up ∘ old) (up root) envelope).and
        (rawProofChosenContextF (up ctx) (up sign) selected (up root)))

theorem realize_rawProofAtChoiceTailF {D : Type choiceD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3)) (old : Fin m→Fin n)
    (ctx sign args index root tail : Fin n) (v : Fin n→D) :
    (rawProofAtChoiceTailF q old ctx sign args index root tail).realize R v ↔
      ∃ envelope selected,ModelsSetPair R (v tail) envelope selected ∧
        ModelsSetPair R selected (v index) (v args) ∧ (R (v root) envelope ∧
          RawProofEnvelope R
            (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ old) j) e) c))
            envelope) ∧
        ∃ earlier payload,ModelsSetPair R (v root) earlier payload ∧
          ∀ row,R row earlier→R row (v ctx) ∨ ModelsSetPair R row (v sign) selected := by
  unfold rawProofAtChoiceTailF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a envelope b selected
  have keep : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) envelope) b) selected ∘
      ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ old)=v ∘ old := by
    funext i
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  simp only [DeltaFormula.realize,realize_actualPair,realize_rawCheckedProofEnvelopeF,
    realize_rawProofChosenContextF,keep,Fin.snoc_castSucc,Fin.snoc_last]

def rawProofAtChoiceF {m n : ℕ} (q : DeltaFormula (m+3))
    (old : Fin m→Fin n) (ctx sign args index evidence : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up root tail =>
    rawProofAtChoiceTailF q (up ∘ old) (up ctx) (up sign) (up args) (up index) root tail

theorem realize_rawProofAtChoiceF {D : Type choiceD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3)) (old : Fin m→Fin n)
    (ctx sign args index evidence : Fin n) (v : Fin n→D) :
    (rawProofAtChoiceF q old ctx sign args index evidence).realize R v ↔
      RawProofAtChoice R
        (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ old) j) e) c))
        (v ctx) (v sign) (v args) (v index) (v evidence) := by
  unfold rawProofAtChoiceF
  let localRule (j e c : D) := q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ old) j) e) c)
  have read : (bindActualPair evidence (fun up root tail =>
      rawProofAtChoiceTailF q (up ∘ old) (up ctx) (up sign) (up args) (up index) root tail)).realize R v ↔
      ∃ root tail,ModelsSetPair R (v evidence) root tail ∧
        ∃ envelope selected,ModelsSetPair R tail envelope selected ∧
          ModelsSetPair R selected (v index) (v args) ∧ (R root envelope ∧ RawProofEnvelope R localRule envelope) ∧
          ∃ earlier payload,ModelsSetPair R root earlier payload ∧
            ∀ row,R row earlier→R row (v ctx) ∨ ModelsSetPair R row (v sign) selected := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a root b tail
    have keep : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) root) b) tail ∘
        ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ old)=v ∘ old := by
      funext i
      simp only [Function.comp_apply,Fin.snoc_castSucc]
    simp only [realize_rawProofAtChoiceTailF,keep,localRule,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨r,t,hrt,e,s,hes,hp,⟨h1,h2⟩,j,k,hjk,sub⟩
    exact ⟨r,t,e,s,j,k,hrt,hes,hp,h1,h2,hjk,sub⟩
  · rintro ⟨r,t,e,s,j,k,hrt,hes,hp,h1,h2,hjk,sub⟩
    exact ⟨r,t,hrt,e,s,hes,hp,⟨h1,h2⟩,j,k,hjk,sub⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawProofAtChoiceF
