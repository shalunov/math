import IU892MZF

/-! Gale–Stewart determinacy. A play is the ordered pair of the two players' streams of natural numbers. A strategy is an internal map on all opponent scripts. Its move at round i is independent of the opponent's present and future moves for I, and of future moves for II. Payoffs range over every internal subset of the play space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def SameAt (f g i : M) : Prop := ∀ a b, Get f i a → Get g i b → a = b

theorem D.SameAt (f g i : α) :
    D fun v : α → M => SameAt (v f) (v g) (v i) := by
  unfold IU.SmallTests.SameAt
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.eq

def AgreeBefore (f g i : M) : Prop := ∀ j, j ∈ₘ i → SameAt f g j

theorem D.AgreeBefore (f g i : α) :
    D fun v : α → M => AgreeBefore (v f) (v g) (v i) := by
  unfold IU.SmallTests.AgreeBefore
  apply D.all
  apply D.imp
  apply D.atom
  apply D.SameAt

def FirstStrategy (s r w : M) : Prop := MapTo s r r ∧
    ∀ x y a b i, Get s x a → Get s y b → i ∈ₘ w →
      AgreeBefore x y i → SameAt a b i

theorem D.FirstStrategy (s r w : α) :
    D fun v : α → M => FirstStrategy (v s) (v r) (v w) := by
  unfold IU.SmallTests.FirstStrategy
  apply D.conj
  apply D.MapTo
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.AgreeBefore
  apply D.SameAt

def SecondStrategy (s r w : M) : Prop := MapTo s r r ∧
    ∀ x y a b i, Get s x a → Get s y b → i ∈ₘ w →
      AgreeBefore x y i → SameAt x y i → SameAt a b i

theorem D.SecondStrategy (s r w : α) :
    D fun v : α → M => SecondStrategy (v s) (v r) (v w) := by
  unfold IU.SmallTests.SecondStrategy
  apply D.conj
  apply D.MapTo
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.AgreeBefore
  apply D.imp
  apply D.SameAt
  apply D.SameAt

def Determined (a r w : M) : Prop := (∃ s, FirstStrategy s r w ∧
    ∀ y x, Get s y x → Get a x y) ∨
    (∃ s, SecondStrategy s r w ∧ ∀ x y, Get s x y → ¬ Get a x y)

theorem D.Determined (a r w : α) :
    D fun v : α → M => Determined (v a) (v r) (v w) := by
  unfold IU.SmallTests.Determined
  apply D.disj
  apply D.ex
  apply D.conj
  apply D.FirstStrategy
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.Get
  apply D.ex
  apply D.conj
  apply D.SecondStrategy
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.neg
  apply D.Get

def AD (w : M) : Prop := ∀ r p a, PowerOf r w w → ProductOf p r r → Sub a p → Determined a r w

theorem D.AD (w : α) :
    D fun v : α → M => AD (v w) := by
  unfold IU.SmallTests.AD
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.PowerOf
  apply D.imp
  apply D.ProductOf
  apply D.imp
  apply D.sub
  apply D.Determined

end IU.SmallTests
