import IUGregoryActualAdmissibleNamedOccurrenceNegation
import IUGregoryActualRawSignedStructuralSplit

open Function
universe ruleD

namespace InvariantsUniversality.GregoryFragment

def RawSignedRowAt {D : Type ruleD} (R : D→D→Prop) (ctx sign packet : D) : Prop :=
  ∃ row,R row ctx ∧ ModelsSetPair R row sign packet

/-- One structural proof child is checked: the old context has the
parent sign, its actual syntax is a negation of the same tuple, and
the proof child uses only the old context plus the opposite body sign. -/
def RawNamedNegationRule {D : Type ruleD} (R : D→D→Prop) (positive : Bool)
    (omega neg yes no ctx evidence children : D) : Prop :=
  ∃ parent body,ModelsSetPair R evidence parent body ∧
    RawSignedRowAt R ctx (if positive then yes else no) parent ∧
    RawNamedNegOccurrence R omega neg parent body ∧
    AdmissibleHenkin.RawSignedCaseChild R ctx (if positive then no else yes) body children

namespace DeltaFormula
open AdmissibleHenkin

def rawSignedRowAtF {n : ℕ} (ctx sign packet : Fin n) : DeltaFormula n :=
  bExists ctx fun up row=>actualPair row (up sign) (up packet)

theorem realize_rawSignedRowAtF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (ctx sign packet : Fin n) (v : Fin n→D) :
    (rawSignedRowAtF ctx sign packet).realize R v ↔ RawSignedRowAt R (v ctx) (v sign) (v packet) := by
  simp only [rawSignedRowAtF,RawSignedRowAt,realize_bExists,realize_actualPair,Fin.snoc_last,Fin.snoc_castSucc]

def rawNamedNegationRuleF {n : ℕ} (positive : Bool)
    (omega neg yes no ctx evidence children : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up parent body =>
    (rawSignedRowAtF (up ctx) (if positive then up yes else up no) parent).and
      ((rawNamedNegOccurrenceF (up omega) (up neg) parent body).and
        (rawSignedCaseChildF (up ctx) (if positive then up no else up yes) body (up children)))

theorem realize_rawNamedNegationRuleF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (omega neg yes no ctx evidence children : Fin n) (v : Fin n→D) :
    (rawNamedNegationRuleF positive omega neg yes no ctx evidence children).realize R v ↔
      RawNamedNegationRule R positive (v omega) (v neg) (v yes) (v no)
        (v ctx) (v evidence) (v children) := by
  unfold rawNamedNegationRuleF RawNamedNegationRule
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s parent t body
  cases positive <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,DeltaFormula.realize,realize_rawSignedRowAtF,
      realize_rawNamedNegOccurrenceF,realize_rawSignedCaseChildF,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula
namespace AdmissibleHenkin

/-- The proof child may be a weakening of the whole signed extension.
Soundness only uses its actual checked earlier context. -/
theorem signed_caseChild_closes_if_new_row_holds
    {D : Type ruleD} {R : D→D→Prop} {yes no ctx sign p children : D}
    (value : D→Prop) (child : RawSignedCaseChild R ctx sign p children)
    (hChildren : ∀ k,R k children→∃ j e c,RawProofNode R k j e c ∧
      RawSignedContextCloses R yes no value j)
    (hold : ∀ row,R row ctx→RawSignedRowHolds R yes no value row)
    (extra : ∀ row,ModelsSetPair R row sign p→RawSignedRowHolds R yes no value row) : False := by
  obtain ⟨k,j,t,hk,hPair,hUse⟩ := child
  obtain ⟨j',e,c,⟨t',hRoot,hTail⟩,hClosed⟩ := hChildren k hk
  obtain ⟨eq,_⟩ := hRoot.components_unique hPair
  subst j'
  exact hClosed (fun row hr=>(hUse row hr).elim (hold row) (extra row))

theorem rawNamedNegationRule_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type ruleD} (I : RelationTape D) (names : ℕ→D)
    {yes no ctx evidence children : ℕ} (hSign : yes≠no) (positive : Bool)
    (check : RawNamedNegationRule (rawMem E) positive omega (nums 1) yes no ctx evidence children)
    (hChildren : ∀ k,rawMem E k children→∃ j e c,RawProofNode (rawMem E) k j e c ∧
      RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  intro hold
  obtain ⟨parent,body,_,⟨row,hr,hRow⟩,neg,hBody⟩ := check
  have eq := B.rawNamedNegOccurrence_value H wf parser I names neg
  cases positive
  · have hNo := (rawSignedRowHolds_no hSign hRow).mp (hold row hr)
    have hYes : B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names body := by
      classical
      by_contra bad
      exact hNo (eq.mpr bad)
    exact signed_caseChild_closes_if_new_row_holds _ hBody hChildren hold
      (fun _ h=>(rawSignedRowHolds_yes hSign h).mpr hYes)
  · have hYes := (rawSignedRowHolds_yes hSign hRow).mp (hold row hr)
    exact signed_caseChild_closes_if_new_row_holds _ hBody hChildren hold
      (fun _ h=>(rawSignedRowHolds_no hSign h).mpr (eq.mp hYes))

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedNegationRuleF
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedNegationRule_sound
