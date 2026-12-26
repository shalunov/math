import IU892DColorList
import IU892DPasteCodes

/-! Internal real codes for lists of labeled rectangles. A marked
address specifies a list position and the two prefix words. A position
exists exactly when it has a marked pair, even if its test is empty. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
open Paste
universe u
variable {M : Type u} [L.Structure M]
variable {J W a c y L L' : M}

def PairAddress (J W k i t s : M) : Prop :=
  ∃ p l r, PairAt J k i p ∧ PairAt J p l r ∧ Get W l t ∧ Get W r s

theorem pairAddressD {α : Type*} (J W k i t s : α) :
    D fun e : α → M => PairAddress (e J) (e W) (e k) (e i) (e t) (e s) := by
  unfold PairAddress
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj
  apply dPairAt; apply D.conj; apply D.Get; apply D.Get

def MarkedPair (J W y i t s : M) : Prop :=
  ∃ k, PairAddress J W k i t s ∧ Marked y k

theorem markedPairD {α : Type*} (J W y i t s : α) :
    D fun e : α → M => MarkedPair (e J) (e W) (e y) (e i) (e t) (e s) := by
  unfold MarkedPair
  apply D.ex; apply D.conj; apply pairAddressD; apply dMarked

def TestCode (J W a c y i N : M) : Prop :=
  ∀ q, q ∈ₘ N ↔ ∃ x z, OP q x z ∧ x ∈ₘ c ∧ z ∈ₘ a ∧
    ∃ t s, MarkedPair J W y i t s ∧ Sub t x ∧ Sub s z

theorem testCodeD {α : Type*} (J W a c y i N : α) :
    D fun e : α → M => TestCode (e J) (e W) (e a) (e c) (e y) (e i) (e N) := by
  unfold TestCode
  apply D.all; apply D.iff; apply D.atom; apply D.ex; apply D.ex
  apply D.conj; apply D.OP; apply D.conj; apply D.atom; apply D.conj; apply D.atom
  apply D.ex; apply D.ex; apply D.conj; apply markedPairD; apply D.conj; apply D.sub; apply D.sub

def ListCode (J W a c y L : M) : Prop :=
  ∀ p, p ∈ₘ L ↔ ∃ i N, OP p i N ∧ (∃ t s, MarkedPair J W y i t s) ∧ TestCode J W a c y i N

theorem listCodeD {α : Type*} (J W a c y L : α) :
    D fun e : α → M => ListCode (e J) (e W) (e a) (e c) (e y) (e L) := by
  unfold ListCode
  apply D.all; apply D.iff; apply D.atom; apply D.ex; apply D.ex
  apply D.conj; apply D.OP; apply D.conj; apply D.ex; apply D.ex; apply markedPairD; apply testCodeD

theorem ListCode.unique (Z : ZF M) (h : ListCode J W a c y L)
    (h' : ListCode J W a c y L') : L = L' :=
  Z.ext fun p => (h p).trans (h' p).symm

#check listCodeD
#check ListCode.unique
#print axioms pairAddressD
#print axioms markedPairD
#print axioms testCodeD
#print axioms listCodeD
#print axioms ListCode.unique
end IU.SmallTests.DMeasure
