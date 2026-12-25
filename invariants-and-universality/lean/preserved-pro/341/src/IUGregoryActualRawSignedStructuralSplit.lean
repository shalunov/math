import IUGregoryActualRawSignedStructuralTableau

open Function
universe proofD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- A case child has an earlier context which uses only the current
rows plus the indicated sign of the *same* concrete assignment packet. -/
def RawSignedCaseChild {D : Type proofD} (R : D→D→Prop)
    (ctx sign input children : D) : Prop :=
  ∃ child earlier payload,R child children ∧ ModelsSetPair R child earlier payload ∧
    ∀ row,R row earlier→R row ctx ∨ ModelsSetPair R row sign input

def RawSignedStructuralRule {D : Type proofD} (R : D→D→Prop)
    (yes no ctx evidence children : D) : Prop :=
  RawSignedContextClash R yes no ctx ∨
    (R evidence children ∧ ∃ earlier payload,ModelsSetPair R evidence earlier payload ∧
      ∀ row,R row earlier→R row ctx) ∨
    (RawSignedCaseChild R ctx yes evidence children ∧
      RawSignedCaseChild R ctx no evidence children)

/-- Each alternative child, whenever used, is read from the actual
earlier proof envelope. Finite context weakening and classical split
do not require an infinitary compactness principle. -/
theorem rawSignedStructuralRule_sound {D : Type proofD} {R : D→D→Prop}
    {yes no ctx evidence children : D} (hSign : yes≠no)
    (hRule : RawSignedStructuralRule R yes no ctx evidence children)
    (value : D→Prop)
    (hChildren : ∀ child,R child children→∃ j e c,RawProofNode R child j e c ∧
      RawSignedContextCloses R yes no value j) :
    RawSignedContextCloses R yes no value ctx := by
  have childClosed (child earlier payload : D) (hc : R child children)
      (hPair : ModelsSetPair R child earlier payload) : RawSignedContextCloses R yes no value earlier := by
    obtain ⟨j,e,c,⟨t,hOuter,_⟩,h⟩ := hChildren child hc
    exact (hOuter.components_unique hPair).1 ▸ h
  rcases hRule with clash | ⟨hit,earlier,payload,shape,sub⟩ | ⟨yesCase,noCase⟩
  · exact rawSignedContextCloses_of_clash hSign clash value
  · exact rawSignedContextCloses_of_subset sub (childClosed evidence earlier payload hit shape)
  · intro hCtx
    classical
    by_cases h : value evidence
    · obtain ⟨child,earlier,payload,hc,hShape,hInside⟩ := yesCase
      apply childClosed child earlier payload hc hShape
      intro row hr
      rcases hInside row hr with old|new
      · exact hCtx row old
      · exact (rawSignedRowHolds_yes hSign new).mpr h
    · obtain ⟨child,earlier,payload,hc,hShape,hInside⟩ := noCase
      apply childClosed child earlier payload hc hShape
      intro row hr
      rcases hInside row hr with old|new
      · exact hCtx row old
      · exact (rawSignedRowHolds_no hSign new).mpr h

theorem actual_rawSignedStructuralProof_sound
    {D : Type proofD} {R : D→D→Prop} (wf : WellFounded R)
    {yes no envelope : D} (hSign : yes≠no)
    (H : RawProofEnvelope R (RawSignedStructuralRule R yes no) envelope) (value : D→Prop) :
    ∀ root,R root envelope → ∀ judgment evidence children,
      RawProofNode R root judgment evidence children →
        RawSignedContextCloses R yes no value judgment :=
  rawProofEnvelope_sound_and_child_read wf H (RawSignedContextCloses R yes no value)
    (fun _ _ _ hRule hChildren=>rawSignedStructuralRule_sound hSign hRule value hChildren)

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawSignedCaseExtensionF {n : ℕ} (ctx sign input earlier : Fin n) : DeltaFormula n :=
  bAll earlier fun up row=>(DeltaFormula.mem row (up ctx)).bOr
    (actualPair row (up sign) (up input))

theorem realize_rawSignedCaseExtensionF {D : Type proofD} (R : D→D→Prop)
    {n : ℕ} (ctx sign input earlier : Fin n) (v : Fin n→D) :
    (rawSignedCaseExtensionF ctx sign input earlier).realize R v ↔
      ∀ row,R row (v earlier)→R row (v ctx) ∨ ModelsSetPair R row (v sign) (v input) := by
  simp only [rawSignedCaseExtensionF,realize_bAll,realize_bOr,realize_actualPair,
    DeltaFormula.realize,Fin.snoc_last,Fin.snoc_castSucc]

def rawSignedCaseChildF {n : ℕ} (ctx sign input children : Fin n) : DeltaFormula n :=
  bExists children fun up child =>
    bindActualPair child fun lift earlier _payload=>
      rawSignedCaseExtensionF (lift (up ctx)) (lift (up sign)) (lift (up input)) earlier

theorem realize_rawSignedCaseChildF {D : Type proofD} (R : D→D→Prop)
    {n : ℕ} (ctx sign input children : Fin n) (v : Fin n→D) :
    (rawSignedCaseChildF ctx sign input children).realize R v ↔
      RawSignedCaseChild R (v ctx) (v sign) (v input) (v children) := by
  rw [rawSignedCaseChildF,realize_bExists,RawSignedCaseChild]
  apply exists_congr
  intro child
  have read := realize_bindActualPair_of_exactRead R (Fin.last n)
    (fun lift earlier _payload =>
      rawSignedCaseExtensionF (lift ctx.castSucc) (lift sign.castSucc) (lift input.castSucc) earlier)
    (Fin.snoc v child)
    (fun earlier _ => ∀ row,R row earlier→R row (v ctx) ∨ ModelsSetPair R row (v sign) (v input))
    (by intro a earlier b payload
        simp only [realize_rawSignedCaseExtensionF,Fin.snoc_last,Fin.snoc_castSucc])
  rw [read,Fin.snoc_last]
  constructor
  · rintro ⟨hc,e,p,hp,inside⟩
    exact ⟨e,p,hc,hp,inside⟩
  · rintro ⟨e,p,hc,hp,inside⟩
    exact ⟨hc,e,p,hp,inside⟩

/-- Concrete Δ checker for the three structural operations. The split
shares the *same* evidence object in the positive and negative branch;
two independent assignments could not certify this disjunction. -/
def rawSignedStructuralRuleF {n : ℕ}
    (yes no ctx evidence children : Fin n) : DeltaFormula n :=
  (rawSignedContextClashF yes no ctx).bOr
    ((rawSignedWeakeningF ctx evidence children).bOr
      ((rawSignedCaseChildF ctx yes evidence children).and (rawSignedCaseChildF ctx no evidence children)))

theorem realize_rawSignedStructuralRuleF {D : Type proofD} (R : D→D→Prop)
    {n : ℕ} (yes no ctx evidence children : Fin n) (v : Fin n→D) :
    (rawSignedStructuralRuleF yes no ctx evidence children).realize R v ↔
      RawSignedStructuralRule R (v yes) (v no) (v ctx) (v evidence) (v children) := by
  simp only [rawSignedStructuralRuleF,RawSignedStructuralRule,realize_bOr,DeltaFormula.realize,
    realize_rawSignedContextClashF,realize_rawSignedWeakeningF,realize_rawSignedCaseChildF]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_rawSignedStructuralProof_sound
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawSignedStructuralRuleF
