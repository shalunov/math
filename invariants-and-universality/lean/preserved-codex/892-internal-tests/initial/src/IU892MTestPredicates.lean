import IU892MEmptySelect

/-! Simultaneous sections of the two actual kinds of tests at lines 1426–1446. The flag z is empty for unary tests. Nonempty z selects binary tests. E is the actual set or relation in that list position. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def AcceptedPair (z t u E x y : M) : Prop := ∃ r, HasBoth t x y r ∧
    ((EmptySet z ∧ r ∈ₘ E) ∨ ((¬ EmptySet z) ∧ ∃ v, Get u x v ∧ Get E r v))

theorem D.AcceptedPair (z t u E x y : α) :
    D fun v : α → M => AcceptedPair (v z) (v t) (v u) (v E) (v x) (v y) := by
  unfold IU.SmallTests.AcceptedPair
  apply D.ex
  apply D.conj
  apply D.HasBoth
  apply D.disj
  apply D.conj
  apply D.EmptySet
  apply D.atom
  apply D.conj
  apply D.neg
  apply D.EmptySet
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.Get

def TestSection (b z t u E x U : M) : Prop := ∀ y, y ∈ₘ b ↔ (y ∈ₘ U ∧ AcceptedPair z t u E x y)

theorem D.TestSection (b z t u E x U : α) :
    D fun v : α → M => TestSection (v b) (v z) (v t) (v u) (v E) (v x) (v U) := by
  unfold IU.SmallTests.TestSection
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.AcceptedPair

def NonmeagerTest (z t u E x U c w : M) : Prop := ∃ b, TestSection b z t u E x U ∧ ¬ MeagerIn b c w

theorem D.NonmeagerTest (z t u E x U c w : α) :
    D fun v : α → M => NonmeagerTest (v z) (v t) (v u) (v E) (v x) (v U) (v c) (v w) := by
  unfold IU.SmallTests.NonmeagerTest
  apply D.ex
  apply D.conj
  apply D.TestSection
  apply D.neg
  apply D.MeagerIn

def AcceptanceSet (a z t u E U H c w : M) : Prop := ∀ x, x ∈ₘ a ↔
    (x ∈ₘ H ∧ NonmeagerTest z t u E x U c w)

theorem D.AcceptanceSet (a z t u E U H c w : α) :
    D fun v : α → M => AcceptanceSet (v a) (v z) (v t) (v u) (v E) (v U) (v H) (v c) (v w) := by
  unfold IU.SmallTests.AcceptanceSet
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.NonmeagerTest

def ReadList (s l z t u U H c w : M) : Prop := ∃ d, d ∈ₘ w ∧ Positive d ∧ Graph s d ∧ Graph l d ∧
    ∀ i E a, Get s i E → Get l i a → AcceptanceSet a z t u E U H c w

theorem D.ReadList (s l z t u U H c w : α) :
    D fun v : α → M => ReadList (v s) (v l) (v z) (v t) (v u) (v U) (v H) (v c) (v w) := by
  unfold IU.SmallTests.ReadList
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Positive
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.AcceptanceSet

def ReadLevels (f g z t u U H c w : M) : Prop := Graph g w ∧
    ∀ k s l, Get f k s → Get g k l → ReadList s l z t u U H c w

theorem D.ReadLevels (f g z t u U H c w : α) :
    D fun v : α → M => ReadLevels (v f) (v g) (v z) (v t) (v u) (v U) (v H) (v c) (v w) := by
  unfold IU.SmallTests.ReadLevels
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.ReadList

def ReadBank (A B z t u U H c w : M) : Prop := Graph B w ∧
    ∀ j f g, Get A j f → Get B j g → ReadLevels f g z t u U H c w

theorem D.ReadBank (A B z t u U H c w : α) :
    D fun v : α → M => ReadBank (v A) (v B) (v z) (v t) (v u) (v U) (v H) (v c) (v w) := by
  unfold IU.SmallTests.ReadBank
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.ReadLevels

end IU.SmallTests
