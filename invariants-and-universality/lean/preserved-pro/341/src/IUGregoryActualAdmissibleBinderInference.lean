import IUGregoryActualAdmissibleNamedBinderRuleSound
import IUGregoryActualAdmissibleNegationInference

open Function
universe ruleD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

/-- One named variable instance. A positive existential uses an
eigenname absent both from the whole kept context and the fixed
parameter names of the admitted input theory. Negative existential
instantiation needs neither freshness restriction. -/
def RawNamedBinderProofRule {D : Type ruleD} (R : D→D→Prop) (positive : Bool)
    (omega binder yes no fixed ctx evidence children : D) : Prop :=
  ∃ parent tail child name,ModelsSetPair R evidence parent tail ∧
    ModelsSetPair R tail child name ∧
    RawSignedRowAt R ctx (if positive then yes else no) parent ∧
    RawNamedBinderOccurrence R omega binder name parent child ∧
    (if positive then ¬R name fixed ∧ RawContextFresh R ctx name else True) ∧
    RawSignedCaseChild R ctx (if positive then yes else no) child children

namespace DeltaFormula

def rawNamedBinderEigenCheckF {n : ℕ} (positive : Bool) (fixed ctx name : Fin n) :
    DeltaFormula n :=
  if positive then (DeltaFormula.mem name fixed).neg.and (rawContextFreshF ctx name)
  else DeltaFormula.equal name name

theorem realize_rawNamedBinderEigenCheckF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (fixed ctx name : Fin n) (v : Fin n→D) :
    (rawNamedBinderEigenCheckF positive fixed ctx name).realize R v ↔
      if positive then ¬R (v name) (v fixed) ∧ RawContextFresh R (v ctx) (v name) else True := by
  cases positive <;> simp only [rawNamedBinderEigenCheckF,Bool.false_eq_true,if_false,if_true,
    DeltaFormula.realize,realize_rawContextFreshF,eq_self]

def rawNamedBinderProofTailF {n : ℕ} (positive : Bool)
    (omega binder yes no fixed ctx parent tail children : Fin n) : DeltaFormula n :=
  bindActualPair tail fun up child name =>
    (rawSignedRowAtF (up ctx) (if positive then up yes else up no) (up parent)).and
      ((rawNamedBinderOccurrenceF (up omega) (up binder) name (up parent) child).and
        ((rawNamedBinderEigenCheckF positive (up fixed) (up ctx) name).and
          (rawSignedCaseChildF (up ctx) (if positive then up yes else up no) child (up children))))

theorem realize_rawNamedBinderProofTailF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (omega binder yes no fixed ctx parent tail children : Fin n)
    (v : Fin n→D) :
    (rawNamedBinderProofTailF positive omega binder yes no fixed ctx parent tail children).realize R v ↔
      ∃ child name,ModelsSetPair R (v tail) child name ∧
        RawSignedRowAt R (v ctx) (if positive then v yes else v no) (v parent) ∧
        RawNamedBinderOccurrence R (v omega) (v binder) name (v parent) child ∧
        (if positive then ¬R name (v fixed) ∧ RawContextFresh R (v ctx) name else True) ∧
        RawSignedCaseChild R (v ctx) (if positive then v yes else v no) child (v children) := by
  unfold rawNamedBinderProofTailF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a child b name
  cases positive <;> simp only [Bool.false_eq_true,if_false,if_true,DeltaFormula.realize,
    realize_rawSignedRowAtF,realize_rawNamedBinderOccurrenceF,realize_rawNamedBinderEigenCheckF,
    realize_rawSignedCaseChildF,Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedBinderProofRuleF {n : ℕ} (positive : Bool)
    (omega binder yes no fixed ctx evidence children : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up parent tail =>
    rawNamedBinderProofTailF positive (up omega) (up binder) (up yes) (up no) (up fixed)
      (up ctx) parent tail (up children)

theorem realize_rawNamedBinderProofRuleF {D : Type ruleD} (R : D→D→Prop)
    {n : ℕ} (positive : Bool) (omega binder yes no fixed ctx evidence children : Fin n)
    (v : Fin n→D) :
    (rawNamedBinderProofRuleF positive omega binder yes no fixed ctx evidence children).realize R v ↔
      RawNamedBinderProofRule R positive (v omega) (v binder) (v yes) (v no) (v fixed)
        (v ctx) (v evidence) (v children) := by
  unfold rawNamedBinderProofRuleF
  have read : (bindActualPair evidence (fun up parent tail =>
      rawNamedBinderProofTailF positive (up omega) (up binder) (up yes) (up no) (up fixed)
        (up ctx) parent tail (up children))).realize R v ↔
      ∃ parent tail,ModelsSetPair R (v evidence) parent tail ∧
        ∃ child name,ModelsSetPair R tail child name ∧
          RawSignedRowAt R (v ctx) (if positive then v yes else v no) parent ∧
          RawNamedBinderOccurrence R (v omega) (v binder) name parent child ∧
          (if positive then ¬R name (v fixed) ∧ RawContextFresh R (v ctx) name else True) ∧
          RawSignedCaseChild R (v ctx) (if positive then v yes else v no) child (v children) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a parent b tail
    simp only [realize_rawNamedBinderProofTailF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨p,t,ht,c,a,ha,hrow,step,free,hchild⟩
    exact ⟨p,t,c,a,ht,ha,hrow,step,free,hchild⟩
  · rintro ⟨p,t,c,a,ht,ha,hrow,step,free,hchild⟩
    exact ⟨p,t,ht,c,a,ha,hrow,step,free,hchild⟩

end DeltaFormula
namespace AdmissibleHenkin

/-- This rule's proof validity quantifies over the assignments of
names on the fixed provisional carrier. The positive case uses
its child's proof at one *new* valuation, while keeping the finite
seed scope and the actual old context exactly true. -/
theorem rawNamedBinderProofRule_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    {D : Type ruleD} (I : RelationTape D) (Seed : (ℕ→D)→Prop)
    {yes no fixed ctx evidence children : ℕ} (hSign : yes≠no) (positive : Bool)
    (keepSeed : ∀ names changed,
      (∀ a,rawMem E (nums a) fixed → names a=changed a) → Seed names → Seed changed)
    (check : RawNamedBinderProofRule (rawMem E) positive omega (nums 2) yes no fixed ctx evidence children)
    (hChildren : ∀ k,rawMem E k children→∃ j e c,RawProofNode (rawMem E) k j e c ∧
      ∀ names,Seed names→RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j) :
    ∀ names,Seed names→RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  intro names hSeed hold
  have childrenAt (v : ℕ→D) (sv : Seed v) (k : ℕ) (hk : rawMem E k children) :
      ∃ j e c,RawProofNode (rawMem E) k j e c ∧
        RawSignedContextCloses (rawMem E) yes no
          (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I v) j := by
    obtain ⟨j,e,c,shape,read⟩ := hChildren k hk
    exact ⟨j,e,c,shape,read v sv⟩
  obtain ⟨p,t,child,a,_,_,⟨row,hr,hRow⟩,step,free,hChild⟩ := check
  cases positive
  · have negative := (rawSignedRowHolds_no hSign hRow).mp (hold row hr)
    have noBody : ¬B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names child :=
      fun hn=>negative (rawNamedBinder_body_positive_implies_parent H B wf parser ext I names step hn)
    exact signed_caseChild_closes_if_new_row_holds _ hChild (childrenAt names hSeed) hold
      (fun _ h=>(rawSignedRowHolds_no hSign h).mpr noBody)
  · obtain ⟨_,fresh,_,_,_,_,_,_,_,ha,_⟩ := H.rawNamedBinderOccurrence_actual_read ext step
    subst a
    obtain ⟨notFixed,freshContext⟩ := (show ¬rawMem E (nums fresh) fixed ∧
      RawContextFresh (rawMem E) ctx (nums fresh) from free)
    obtain ⟨a,held,body⟩ := rawNamedBinder_fresh_positive_step H B wf parser ext I names
      hSign step hr hRow freshContext hold
    have kept : Seed (reassignName names fresh a) := by
      apply keepSeed names _ _ hSeed
      intro k hk
      have neq : k≠fresh := fun eq=>notFixed (eq ▸ hk)
      simp only [reassignName,if_neg neq]
    exact signed_caseChild_closes_if_new_row_holds _ hChild (childrenAt _ kept) held
      (fun _ h=>(rawSignedRowHolds_yes hSign h).mpr body)

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedBinderProofRuleF
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedBinderProofRule_sound
