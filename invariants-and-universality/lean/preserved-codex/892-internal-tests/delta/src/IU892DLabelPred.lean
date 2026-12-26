import IU892DGrowth

/-! The matching relation with strict budget, indexed bijectively by labelings. Repetitions count separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def ColorTest (N F a c mu d j w : M) : Prop := BorelRelation N c w ∧
  (∀ x y, Get N x y ↔ x ∈ₘ c ∧ y ∈ₘ a ∧ ∃ t s, Get F t s ∧ Sub t x ∧ Sub s y) ∧
  ∀ x v, x ∈ₘ c → Section v N x c → Budget mu v j ∧
    (∃ o q, One o ∧ RatCode o q w ∧ RatLess o q o d ∧ ¬ PositiveAt mu v o q)

theorem D.ColorTest (N F a c mu d j w : α) :
    D fun v : α → M => ColorTest (v N) (v F) (v a) (v c) (v mu) (v d) (v j) (v w) := by
  unfold IU.SmallTests.ColorTest
  apply D.conj
  apply D.BorelRelation
  apply D.conj
  apply D.all
  apply D.all
  apply D.iff
  apply D.Get
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.sub
  apply D.sub
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Section
  apply D.conj
  apply D.Budget
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.One
  apply D.conj
  apply D.RatCode
  apply D.conj
  apply D.RatLess
  apply D.neg
  apply D.PositiveAt

def ColorList (L T H a c mu d j w : M) : Prop := ∃ F n g, PowerOf F T H ∧ n ∈ₘ w ∧ Positive n ∧ Graph L n ∧
    MapTo g n F ∧ InjectiveOn g ∧ (∀ p, p ∈ₘ F → ∃ i, Get g i p) ∧
    ∀ i p N, Get g i p → Get L i N → ColorTest N p a c mu d j w

theorem D.ColorList (L T H a c mu d j w : α) :
    D fun v : α → M => ColorList (v L) (v T) (v H) (v a) (v c) (v mu) (v d) (v j) (v w) := by
  unfold IU.SmallTests.ColorList
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.PowerOf
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Positive
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.InjectiveOn
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.Get
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.ColorTest

end IU.SmallTests
