import IU892MBounds

/-! The ordered acceptance predicate before taking the intersection over the budget index. It quantifies one meager exception set for each complete tuple, independently of the index. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def EveryFirst (t x f c w : M) : Prop := ∃ b, MeagerIn b c w ∧
    ∀ y r, y ∈ₘ c → HasBoth t x y r → (¬ y ∈ₘ b) →
      ∀ i a, i ∈ₘ w → Get f i a → r ∈ₘ a

theorem D.EveryFirst (t x f c w : α) :
    D fun v : α → M => EveryFirst (v t) (v x) (v f) (v c) (v w) := by
  unfold IU.SmallTests.EveryFirst
  apply D.ex
  apply D.conj
  apply D.MeagerIn
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.HasBoth
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Get
  apply D.atom

def EverySecond (t u x f c w : M) : Prop := ∃ b, MeagerIn b c w ∧
    ∀ y r v, y ∈ₘ c → HasBoth t x y r → Get u x v → (¬ y ∈ₘ b) →
      ∀ i a, i ∈ₘ w → Get f i a → Get a r v

theorem D.EverySecond (t u x f c w : α) :
    D fun v : α → M => EverySecond (v t) (v u) (v x) (v f) (v c) (v w) := by
  unfold IU.SmallTests.EverySecond
  apply D.ex
  apply D.conj
  apply D.MeagerIn
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.HasBoth
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Get
  apply D.Get

def AllFirst (P n t f c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ EveryFirst t x f c w)

theorem D.AllFirst (P n t f c w : α) :
    D fun v : α → M => AllFirst (v P) (v n) (v t) (v f) (v c) (v w) := by
  unfold IU.SmallTests.AllFirst
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.EveryFirst

def AllSecond (P n t u f c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ EverySecond t u x f c w)

theorem D.AllSecond (P n t u f c w : α) :
    D fun v : α → M => AllSecond (v P) (v n) (v t) (v u) (v f) (v c) (v w) := by
  unfold IU.SmallTests.AllSecond
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.EverySecond

theorem D.Budget (mu a d : α) : D fun e : α → M => Budget (e mu) (e a) (e d) := by
  unfold IU.SmallTests.Budget
  apply D.all; apply D.imp; apply D.One; apply D.neg; apply D.PositiveAt

def FirstCosts (f mu c w : M) : Prop := Graph f w ∧
    ∀ i a, Get f i a → BorelSet a c w ∧ (Positive i → Budget mu a i)

theorem D.FirstCosts (f mu c w : α) :
    D fun v : α → M => FirstCosts (v f) (v mu) (v c) (v w) := by
  unfold IU.SmallTests.FirstCosts
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.conj
  apply D.BorelSet
  apply D.imp
  apply D.Positive
  apply D.Budget

def SecondCosts (f nu c w : M) : Prop := Graph f w ∧
    ∀ i a, Get f i a → BorelRelation a c w ∧
      (Positive i → ∀ r b, r ∈ₘ c → Section b a r c → Budget nu b i)

theorem D.SecondCosts (f nu c w : α) :
    D fun v : α → M => SecondCosts (v f) (v nu) (v c) (v w) := by
  unfold IU.SmallTests.SecondCosts
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.conj
  apply D.BorelRelation
  apply D.imp
  apply D.Positive
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Section
  apply D.Budget

end IU.SmallTests
