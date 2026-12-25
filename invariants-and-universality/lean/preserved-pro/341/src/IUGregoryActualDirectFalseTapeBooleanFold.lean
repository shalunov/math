import IUGregoryActualDirectFalseTapeAtomic
import IUGregoryActualCollectedRunChart

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawRunAllValue {D : Type u} (R : D→D→Prop) (domain graph bit : D) : Prop :=
  ∀ k,R k domain→RawRunValue R graph k bit

def RawRunSomeValue {D : Type u} (R : D→D→Prop) (domain graph bit : D) : Prop :=
  ∃ k,R k domain ∧ RawRunValue R graph k bit

def RawRunBooleanFold {D : Type u} (R : D→D→Prop)
    (useAll : Bool) (domain graph zero one out : D) : Prop :=
  if useAll then
    (out=one ∧ RawRunAllValue R domain graph one) ∨
    (out=zero ∧ RawRunSomeValue R domain graph zero)
  else
    (out=one ∧ RawRunSomeValue R domain graph one) ∨
    (out=zero ∧ RawRunAllValue R domain graph zero)

namespace DeltaFormula

def rawRunAllValueF {n : ℕ} (domain graph bit : Fin n) : DeltaFormula n :=
  bAll domain (fun up k=>rawRunValue (up graph) k (up bit))

def rawRunSomeValueF {n : ℕ} (domain graph bit : Fin n) : DeltaFormula n :=
  bExists domain (fun up k=>rawRunValue (up graph) k (up bit))

theorem realize_rawRunAllValueF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (domain graph bit : Fin n) (t : Fin n→D) :
    (rawRunAllValueF domain graph bit).realize R t ↔
      RawRunAllValue R (t domain) (t graph) (t bit) := by
  simp [rawRunAllValueF,RawRunAllValue,realize_bAll,realize_rawRunValue]

theorem realize_rawRunSomeValueF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (domain graph bit : Fin n) (t : Fin n→D) :
    (rawRunSomeValueF domain graph bit).realize R t ↔
      RawRunSomeValue R (t domain) (t graph) (t bit) := by
  simp [rawRunSomeValueF,RawRunSomeValue,realize_bExists,realize_rawRunValue]

def rawRunBooleanFoldF {n : ℕ} (useAll : Bool) (domain graph zero one out : Fin n) :
    DeltaFormula n :=
  let yes := if useAll then rawRunAllValueF domain graph one
    else rawRunSomeValueF domain graph one
  let no := if useAll then rawRunSomeValueF domain graph zero
    else rawRunAllValueF domain graph zero
  ((DeltaFormula.equal out one).and yes).bOr ((DeltaFormula.equal out zero).and no)

theorem realize_rawRunBooleanFoldF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (useAll : Bool) (domain graph zero one out : Fin n) (t : Fin n→D) :
    (rawRunBooleanFoldF useAll domain graph zero one out).realize R t ↔
      RawRunBooleanFold R useAll (t domain) (t graph) (t zero) (t one) (t out) := by
  cases useAll <;> simp [rawRunBooleanFoldF,RawRunBooleanFold,realize_bOr,DeltaFormula.realize,
    realize_rawRunAllValueF,realize_rawRunSomeValueF]

end DeltaFormula

/- Covered genuine child rows have exact signs. Therefore both
universal and existential fold rules are independent of enumeration,
duplicates, and any irrelevant rows in the enclosing proof chart. -/
theorem RawRunGraphOn.actual_boolean_contents {D : Type u} {R : D→D→Prop}
    {domain graph zero one : D} (g : RawRunGraphOn R domain graph)
    (ne : zero≠one) (truth : D→Prop)
    (read : ∀ k b,RawRunValue R graph k b→(b=zero ∨ b=one) ∧ (b=one ↔ truth k)) :
    (∀ k,R k domain→(RawRunValue R graph k one ↔ truth k)) ∧
    (∀ k,R k domain→(RawRunValue R graph k zero ↔ ¬truth k)) := by
  constructor
  · intro k hk
    constructor
    · intro h
      exact ((read k one h).2).mp rfl
    · intro trueK
      obtain ⟨b,hb⟩ := g.2 k hk
      have eq := ((read k b hb).2).mpr trueK
      exact eq ▸ hb
  · intro k hk
    constructor
    · intro h yes
      exact ne (((read k zero h).2).mpr yes)
    · intro no
      obtain ⟨b,hb⟩ := g.2 k hk
      rcases (read k b hb).1 with eq|eq
      · exact eq ▸ hb
      · exact (no (((read k b hb).2).mp eq)).elim

theorem RawRunBooleanFold.range {D : Type u} {R : D→D→Prop}
    {useAll : Bool} {domain graph zero one out : D}
    (h : RawRunBooleanFold R useAll domain graph zero one out) : out=zero ∨ out=one := by
  cases useAll <;> rcases h with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inr e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inl e

theorem RawRunGraphOn.actual_boolean_fold {D : Type u} {R : D→D→Prop}
    {domain graph zero one out : D} (g : RawRunGraphOn R domain graph)
    (ne : zero≠one) (truth : D→Prop)
    (read : ∀ k b,RawRunValue R graph k b→(b=zero ∨ b=one) ∧ (b=one ↔ truth k))
    (useAll : Bool) :
    RawRunBooleanFold R useAll domain graph zero one out ↔
      if useAll then
        (out=one ∧ ∀ k,R k domain→truth k) ∨ (out=zero ∧ ¬∀ k,R k domain→truth k)
      else
        (out=one ∧ ∃ k,R k domain ∧ truth k) ∨ (out=zero ∧ ¬∃ k,R k domain ∧ truth k) := by
  obtain ⟨yes,no⟩ := g.actual_boolean_contents ne truth read
  have ay : RawRunAllValue R domain graph one ↔ ∀ k,R k domain→truth k :=
    ⟨fun h k hk=>(yes k hk).mp (h k hk),fun h k hk=>(yes k hk).mpr (h k hk)⟩
  have sy : RawRunSomeValue R domain graph one ↔ ∃ k,R k domain ∧ truth k :=
    ⟨fun ⟨k,hk,hr⟩=>⟨k,hk,(yes k hk).mp hr⟩,fun ⟨k,hk,ht⟩=>⟨k,hk,(yes k hk).mpr ht⟩⟩
  have an : RawRunAllValue R domain graph zero ↔ ¬∃ k,R k domain ∧ truth k := by
    constructor
    · rintro h ⟨k,hk,ht⟩
      exact (no k hk).mp (h k hk) ht
    · exact fun h k hk=>(no k hk).mpr (fun ht=>h ⟨k,hk,ht⟩)
  have sn : RawRunSomeValue R domain graph zero ↔ ¬∀ k,R k domain→truth k := by
    constructor
    · rintro ⟨k,hk,hr⟩ h
      exact (no k hk).mp hr (h k hk)
    · intro h
      by_contra noRow
      apply h
      intro k hk
      by_contra hFalse
      exact noRow ⟨k,hk,(no k hk).mpr hFalse⟩
  cases useAll <;> simp [RawRunBooleanFold,ay,sy,an,sn]

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawRunBooleanFoldF
#print axioms InvariantsUniversality.GregoryFragment.RawRunGraphOn.actual_boolean_fold
