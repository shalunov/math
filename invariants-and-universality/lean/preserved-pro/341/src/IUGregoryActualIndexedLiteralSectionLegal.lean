import IUGregoryActualOriginalIndexedTheoryData
import IUGregoryActualSemanticReadBank
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe fixedD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- Fix the actual ambient index of an indexed theory without changing
its bounded program, witnesses, formula addresses, or assignments.
The ordinary Legal width slot is checked by its physical numeral. -/
def fixedIndexedTheoryF (q : DeltaFormula 5) : DeltaFormula 5 :=
  bindActualPair 0 fun up width saved =>
    (DeltaFormula.equal (up 1) width).and
      (bindActualPair saved fun lift index param =>
        q.relabelSlots ![index,param,lift (up 2),lift (up 3),lift (up 4)])

private theorem realize_fixedIndexedInner
    {D : Type fixedD} (R : D→D→Prop) (q : DeltaFormula 5)
    {n : ℕ} (saved root y z : Fin n) (v : Fin n→D) :
    (bindActualPair saved (fun lift index param =>
      q.relabelSlots ![index,param,lift root,lift y,lift z])).realize R v ↔
      ∃ index param,ModelsSetPair R (v saved) index param ∧
        q.realize R ![index,param,v root,v y,v z] := by
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro ss index tt param
  rw [realize_relabelSlots]
  apply Iff.of_eq
  apply congrArg (q.realize R)
  funext i
  fin_cases i <;> simp [Function.comp_apply]

theorem realize_fixedIndexedTheoryF
    {D : Type fixedD} (R : D→D→Prop) (q : DeltaFormula 5)
    (param widthCheck root y z width saved index fixed : D)
    (hParam : ModelsSetPair R param width saved)
    (hSaved : ModelsSetPair R saved index fixed) :
    (fixedIndexedTheoryF q).realize R ![param,widthCheck,root,y,z] ↔
      widthCheck=width ∧ q.realize R ![index,fixed,root,y,z] := by
  let v : Fin 5→D := ![param,widthCheck,root,y,z]
  have read : (fixedIndexedTheoryF q).realize R v ↔
      ∃ w s,ModelsSetPair R param w s ∧ widthCheck=w ∧
        ∃ i c,ModelsSetPair R s i c ∧ q.realize R ![i,c,root,y,z] := by
    unfold fixedIndexedTheoryF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a w b s
    rw [DeltaFormula.realize,realize_fixedIndexedInner] <;> rfl
  change (fixedIndexedTheoryF q).realize R v ↔ _
  rw [read]
  constructor
  · rintro ⟨w,s,p,hw,i,c,pt,h⟩
    obtain ⟨ew,es⟩ := p.components_unique hParam
    subst s
    obtain ⟨ei,ec⟩ := pt.components_unique hSaved
    exact ⟨hw.trans ew,ei ▸ ec ▸ h⟩
  · rintro ⟨hW,h⟩
    exact ⟨width,saved,hParam,hW,index,fixed,hSaved,h⟩

end DeltaFormula
namespace ActualOriginalIndexedTheory

/-- One fixed admitted index gives the actual Legal theory of that
literal type. This is semantic readback of exactly the original
signed parser rows, not a newly manufactured countable theory. -/
theorem actual_fixed_index_section_legal_exact
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)
    (i : {x : ℕ // rawMem E x J})
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {saved param : ℕ} (hSaved : ModelsSetPair (rawMem E) saved i.val T.typeParam)
    (hParam : ModelsSetPair (rawMem E) param (nums n) saved) :
    ∃ A : ActualOriginalAdmittedTheory.{fixedD} (E:=E) nums B n
        (B.markedSelectedFormula wf nums n '' T.typeRoots i.val),
      A.param=param ∧ A.q=DeltaFormula.fixedIndexedTheoryF T.q := by
  let R := rawMem E
  let q := DeltaFormula.fixedIndexedTheoryF T.q
  have read (m p y z : ℕ) :
      q.realize R ![param,nums m,p,y,z] ↔
        nums m=nums n ∧ T.q.realize R ![i.val,T.typeParam,p,y,z] :=
    DeltaFormula.realize_fixedIndexedTheoryF R T.q param (nums m) p y z (nums n) saved
      i.val T.typeParam hParam hSaved
  refine ⟨⟨param,q,?_,?_,?_⟩,rfl,rfl⟩
  · intro m p y z h
    exact H.nat_injective ((read m p y z).mp h).1
  · intro p y z h
    exact T.typedMarked i.val i.property p y z ((read n p y z).mp h).2
  · intro D I hEq t
    have selected (p y z : ℕ) (h : T.q.realize R ![i.val,T.typeParam,p,y,z]) :
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t true ↔
          (B.markedSelectedFormula wf nums n p).realize (originalAddressTape nums I) t := by
      obtain ⟨typed,marked⟩ := T.typedMarked i.val i.property p y z h
      exact B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed marked I hEq t
    constructor
    · intro ht p y z h
      have test := (read n p y z).mp h
      exact (selected p y z test.2).mpr (ht _ ⟨p,⟨y,z,test.2⟩,rfl⟩)
    · intro ht f hf
      obtain ⟨p,⟨y,z,h⟩,rfl⟩ := hf
      exact (selected p y z h).mp (ht p y z ((read n p y z).mpr ⟨rfl,h⟩))


/-- One fixed admitted index gives the actual Legal theory of that
literal type. This is semantic readback of exactly the original
signed parser rows, not a newly manufactured countable theory. -/
theorem actual_fixed_index_section_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)
    (i : {x : ℕ // rawMem E x J})
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b) :
    Nonempty (ActualOriginalAdmittedTheory.{fixedD} (E:=E) nums B n
      (B.markedSelectedFormula wf nums n '' T.typeRoots i.val)) := by
  obtain ⟨saved,hSaved⟩ := pair i.val T.typeParam
  obtain ⟨param,hParam⟩ := pair (nums n) saved
  obtain ⟨A,_,_⟩ := T.actual_fixed_index_section_legal_exact i wf parser H tags hn hb hnb hSaved hParam
  exact ⟨A⟩

end ActualOriginalIndexedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalIndexedTheory.actual_fixed_index_section_legal
