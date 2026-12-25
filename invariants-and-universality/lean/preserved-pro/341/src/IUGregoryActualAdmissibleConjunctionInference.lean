import IUGregoryActualAdmissibleNamedConjunctionRule
import IUGregoryActualAdmissibleNegationInference
import IUGregoryActualRawPairRowExtensionality

open Function
universe ruleD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

def RawNamedConjunctionProofChoices {D : Type ruleD} (R : D→D→Prop)
    (positive : Bool) (yes no ctx body args box children : D) : Prop :=
  if positive then
    (∃ k,R k body ∧ ModelsSetPair R box k args) ∧ RawSignedCaseChild R ctx yes box children
  else
    ∀ k,R k body → ∃ p,R p box ∧ ModelsSetPair R p k args ∧ RawSignedCaseChild R ctx no p children

/-- For a true conjunction one actual child suffices as a checked
extension. For a false conjunction the rule has a closure proof for
every actual child; their concrete named packets are in one actual
bounded evidence bank. -/
def RawNamedConjunctionProofRule {D : Type ruleD} (R : D→D→Prop) (positive : Bool)
    (omega all yes no ctx evidence children : D) : Prop :=
  ∃ parent tail body rest args box,
    ModelsSetPair R evidence parent tail ∧ ModelsSetPair R tail body rest ∧
      ModelsSetPair R rest args box ∧
      RawSignedRowAt R ctx (if positive then yes else no) parent ∧
      RawNamedConjunctionOccurrence R omega all parent body args ∧
      RawNamedConjunctionProofChoices R positive yes no ctx body args box children

namespace DeltaFormula

def rawNamedConjunctionProofChoicesF {n : ℕ} (positive : Bool)
    (yes no ctx body args box children : Fin n) : DeltaFormula n :=
  if positive then
    (bExists body fun up k=>actualPair (up box) k (up args)).and
      (rawSignedCaseChildF ctx yes box children)
  else
    bAll body fun up k=>bExists (up box) fun lift p=>
      (actualPair p (lift k) (lift (up args))).and
        (rawSignedCaseChildF (lift (up ctx)) (lift (up no)) p (lift (up children)))

theorem realize_rawNamedConjunctionProofChoicesF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (yes no ctx body args box children : Fin n) (v : Fin n→D) :
    (rawNamedConjunctionProofChoicesF positive yes no ctx body args box children).realize R v ↔
      RawNamedConjunctionProofChoices R positive (v yes) (v no) (v ctx)
        (v body) (v args) (v box) (v children) := by
  cases positive <;> simp only [rawNamedConjunctionProofChoicesF,RawNamedConjunctionProofChoices,
    Bool.false_eq_true,if_false,if_true,DeltaFormula.realize,realize_bAll,realize_bExists,
    realize_actualPair,realize_rawSignedCaseChildF,Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedConjProofArgsF {n : ℕ} (positive : Bool)
    (omega all yes no ctx parent body rest children : Fin n) : DeltaFormula n :=
  bindActualPair rest fun up args box =>
    (rawSignedRowAtF (up ctx) (if positive then up yes else up no) (up parent)).and
      ((rawNamedConjunctionOccurrenceF (up omega) (up all) (up parent) (up body) args).and
        (rawNamedConjunctionProofChoicesF positive (up yes) (up no) (up ctx) (up body) args box (up children)))

theorem realize_rawNamedConjProofArgsF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool)
    (omega all yes no ctx parent body rest children : Fin n) (v : Fin n→D) :
    (rawNamedConjProofArgsF positive omega all yes no ctx parent body rest children).realize R v ↔
      ∃ args box,ModelsSetPair R (v rest) args box ∧
        RawSignedRowAt R (v ctx) (if positive then v yes else v no) (v parent) ∧
        RawNamedConjunctionOccurrence R (v omega) (v all) (v parent) (v body) args ∧
        RawNamedConjunctionProofChoices R positive (v yes) (v no) (v ctx) (v body) args box (v children) := by
  unfold rawNamedConjProofArgsF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a args b box
  cases positive <;> simp only [Bool.false_eq_true,if_false,if_true,
    DeltaFormula.realize,realize_rawSignedRowAtF,realize_rawNamedConjunctionOccurrenceF,
    realize_rawNamedConjunctionProofChoicesF,Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedConjProofBodyF {n : ℕ} (positive : Bool)
    (omega all yes no ctx parent tail children : Fin n) : DeltaFormula n :=
  bindActualPair tail fun up body rest =>
    rawNamedConjProofArgsF positive (up omega) (up all) (up yes) (up no) (up ctx)
      (up parent) body rest (up children)

theorem realize_rawNamedConjProofBodyF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool)
    (omega all yes no ctx parent tail children : Fin n) (v : Fin n→D) :
    (rawNamedConjProofBodyF positive omega all yes no ctx parent tail children).realize R v ↔
      ∃ body rest,ModelsSetPair R (v tail) body rest ∧
        ∃ args box,ModelsSetPair R rest args box ∧
          RawSignedRowAt R (v ctx) (if positive then v yes else v no) (v parent) ∧
          RawNamedConjunctionOccurrence R (v omega) (v all) (v parent) body args ∧
          RawNamedConjunctionProofChoices R positive (v yes) (v no) (v ctx) body args box (v children) := by
  unfold rawNamedConjProofBodyF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a body b rest
  simp only [realize_rawNamedConjProofArgsF,Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedConjunctionProofRuleF {n : ℕ} (positive : Bool)
    (omega all yes no ctx evidence children : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up parent tail =>
    rawNamedConjProofBodyF positive (up omega) (up all) (up yes) (up no)
      (up ctx) parent tail (up children)

theorem realize_rawNamedConjunctionProofRuleF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (omega all yes no ctx evidence children : Fin n) (v : Fin n→D) :
    (rawNamedConjunctionProofRuleF positive omega all yes no ctx evidence children).realize R v ↔
      RawNamedConjunctionProofRule R positive (v omega) (v all) (v yes) (v no)
        (v ctx) (v evidence) (v children) := by
  unfold rawNamedConjunctionProofRuleF
  have read : (bindActualPair evidence (fun up parent tail =>
      rawNamedConjProofBodyF positive (up omega) (up all) (up yes) (up no)
        (up ctx) parent tail (up children))).realize R v ↔
      ∃ p t,ModelsSetPair R (v evidence) p t ∧
        ∃ b r,ModelsSetPair R t b r ∧
          ∃ a box,ModelsSetPair R r a box ∧
            RawSignedRowAt R (v ctx) (if positive then v yes else v no) p ∧
            RawNamedConjunctionOccurrence R (v omega) (v all) p b a ∧
            RawNamedConjunctionProofChoices R positive (v yes) (v no) (v ctx) b a box (v children) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a p b t
    simp only [realize_rawNamedConjProofBodyF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨p,t,ht,b,r,hr,a,box,hp,hq,hc,h⟩
    exact ⟨p,t,b,r,a,box,ht,hr,hp,hq,hc,h⟩
  · rintro ⟨p,t,b,r,a,box,ht,hr,hp,hq,hc,h⟩
    exact ⟨p,t,ht,b,r,hr,a,box,hp,hq,hc,h⟩

end DeltaFormula
namespace AdmissibleHenkin

theorem rawNamedConjunctionProofRule_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    {D : Type ruleD} (I : RelationTape D) (names : ℕ→D)
    {yes no ctx evidence children : ℕ} (hSign : yes≠no) (positive : Bool)
    (check : RawNamedConjunctionProofRule (rawMem E) positive omega (nums 3) yes no ctx evidence children)
    (hChildren : ∀ k,rawMem E k children→∃ j e c,RawProofNode (rawMem E) k j e c ∧
      RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  intro hold
  obtain ⟨_,_,b,_,a,packet,_,_,_,⟨row,hr,hRow⟩,formed,choice⟩ := check
  cases positive
  · have parentNo := (rawSignedRowHolds_no hSign hRow).mp (hold row hr)
    obtain ⟨k,failed,hk,hf,hNot⟩ := B.rawNamedConjunction_false_has_actual_named_child H wf parser pair I names formed parentNo
    rcases (show ∀ k,rawMem E k b → ∃ q,rawMem E q packet ∧ ModelsSetPair (rawMem E) q k a ∧
      RawSignedCaseChild (rawMem E) ctx no q children from choice) k hk with ⟨q,_,hq,hChild⟩
    have eq := hf.gammaPrefix_same_row ext hq
    exact signed_caseChild_closes_if_new_row_holds _ hChild hChildren hold
      (fun _ h=>(rawSignedRowHolds_no hSign h).mpr (eq ▸ hNot))
  · have parentYes := (rawSignedRowHolds_yes hSign hRow).mp (hold row hr)
    obtain ⟨⟨k,hk,hp⟩,hChild⟩ := (show
      (∃ k,rawMem E k b ∧ ModelsSetPair (rawMem E) packet k a) ∧
      RawSignedCaseChild (rawMem E) ctx yes packet children from choice)
    have hYes := (B.rawNamedConjunction_read H wf parser pair I names formed).mp parentYes k hk packet hp
    exact signed_caseChild_closes_if_new_row_holds _ hChild hChildren hold
      (fun _ h=>(rawSignedRowHolds_yes hSign h).mpr hYes)

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedConjunctionProofRuleF
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedConjunctionProofRule_sound
