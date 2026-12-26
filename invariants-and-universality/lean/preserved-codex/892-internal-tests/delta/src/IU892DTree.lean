import IU892MCategory

/-! Indexing the branch search by all internal naturals. Nodes are represented by arbitrary infinite extensions of their prefixes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def LowMove (g f i : M) : Prop := ∃ a b, Get g i a ∧ Get f i b ∧ a ∈ₘ b

theorem D.LowMove (g f i : α) :
    D fun v : α → M => LowMove (v g) (v f) (v i) := by
  unfold IU.SmallTests.LowMove
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.Get
  apply D.atom

def MinimalScript (q f i w : M) : Prop := Get q i f ∧ ∀ j k g, j ∈ₘ i → Succ k j →
    MapTo g w w → Get q k g → AgreeBefore f g j → ¬ LowMove g f j

theorem D.MinimalScript (q f i w : α) :
    D fun v : α → M => MinimalScript (v q) (v f) (v i) (v w) := by
  unfold IU.SmallTests.MinimalScript
  apply D.conj
  apply D.Get
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Succ
  apply D.imp
  apply D.MapTo
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.AgreeBefore
  apply D.neg
  apply D.LowMove

def Stem (h i w : M) : Prop := i ∈ₘ w ∧ MapTo h i w

theorem D.Stem (h i w : α) :
    D fun v : α → M => Stem (v h) (v i) (v w) := by
  unfold IU.SmallTests.Stem
  apply D.conj
  apply D.atom
  apply D.MapTo

def PastMove (q f i j k : M) : Prop := ∃ g, Get q j g ∧ AgreeBefore f g i ∧ Get g i k

theorem D.PastMove (q f i j k : α) :
    D fun v : α → M => PastMove (v q) (v f) (v i) (v j) (v k) := by
  unfold IU.SmallTests.PastMove
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.AgreeBefore
  apply D.Get

def AtScript (q w i k : M) : Prop := ∃ j g, Succ j i ∧ MapTo g w w ∧ MinimalScript q g j w ∧ Get g i k

theorem D.AtScript (q w i k : α) :
    D fun v : α → M => AtScript (v q) (v w) (v i) (v k) := by
  unfold IU.SmallTests.AtScript
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.MinimalScript
  apply D.Get

end IU.SmallTests
