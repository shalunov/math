import IU892DUnaryPred
import IU892DPasteCodes

/-! A real codes a list of open tests. At each position a zero tag
records presence, even for an empty test. Successor tags record the
indices of basic cylinders contained in that test. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
open Paste
universe u
variable {M : Type u} [L.Structure M]
variable {J W c y L L' : M}

def UEntry (J W c y i E : M) : Prop :=
  ∀ x, x ∈ₘ E ↔ x ∈ₘ c ∧ ∃ l t n s, PairAt J l i t ∧ Marked y l ∧
    Succ t n ∧ Get W n s ∧ Sub s x

theorem uEntryD {α : Type*} (J W c y i E : α) :
    D fun e : α → M => UEntry (e J) (e W) (e c) (e y) (e i) (e E) := by
  unfold UEntry
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt
  apply D.conj; apply dMarked; apply D.conj; apply D.Succ; apply D.conj; apply D.Get; apply D.sub

def UCode (J W c y L : M) : Prop :=
  ∀ p, p ∈ₘ L ↔ ∃ i E, OP p i E ∧ (∃ l z, PairAt J l i z ∧ EmptySet z ∧ Marked y l) ∧
    UEntry J W c y i E

theorem uCodeD {α : Type*} (J W c y L : α) :
    D fun e : α → M => UCode (e J) (e W) (e c) (e y) (e L) := by
  unfold UCode
  apply D.all; apply D.iff; apply D.atom; apply D.ex; apply D.ex
  apply D.conj; apply D.OP; apply D.conj; apply D.ex; apply D.ex
  apply D.conj; apply dPairAt; apply D.conj; apply D.EmptySet; apply dMarked; apply uEntryD

theorem UCode.unique (Z : ZF M) (h : UCode J W c y L) (h' : UCode J W c y L') : L = L' :=
  Z.ext fun p => (h p).trans (h' p).symm

def UTag (J W c L l : M) : Prop :=
  ∃ i t E, PairAt J l i t ∧ Get L i E ∧
    (EmptySet t ∨ ∃ n s, Succ t n ∧ Get W n s ∧ ∀ x, x ∈ₘ c → Sub s x → x ∈ₘ E)

theorem uTagD {α : Type*} (J W c L l : α) :
    D fun e : α → M => UTag (e J) (e W) (e c) (e L) (e l) := by
  unfold UTag
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj; apply D.Get
  apply D.disj; apply D.EmptySet; apply D.ex; apply D.ex; apply D.conj; apply D.Succ
  apply D.conj; apply D.Get; apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply D.atom

#check uCodeD
#check UCode.unique
#print axioms uEntryD
#print axioms uCodeD
#print axioms UCode.unique
#print axioms uTagD
end IU.SmallTests.DMeasure
