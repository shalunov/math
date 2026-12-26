import IU892DColorBank

/-! The uniform finite sample space is the set of all q-valued labelings. The selected bins have label zero. The mask retains exactly the positions in the lower budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def Unary (E f z c : M) : Prop := ∀ x, x ∈ₘ E ↔ x ∈ₘ c ∧ ∃ s, Get f s z ∧ Sub s x

theorem D.Unary (E f z c : α) :
    D fun v : α → M => Unary (v E) (v f) (v z) (v c) := by
  unfold IU.SmallTests.Unary
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.sub

def RawList (R T q z c w : M) : Prop := ∃ F n g, PowerOf F T q ∧ n ∈ₘ w ∧ Positive n ∧ Graph R n ∧
    MapTo g n F ∧ InjectiveOn g ∧ (∀ p, p ∈ₘ F → ∃ i, Get g i p) ∧
    ∀ i p E, Get g i p → Get R i E → Unary E p z c ∧ BorelSet E c w

theorem D.RawList (R T q z c w : α) :
    D fun v : α → M => RawList (v R) (v T) (v q) (v z) (v c) (v w) := by
  unfold IU.SmallTests.RawList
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
  apply D.conj
  apply D.Unary
  apply D.BorelSet

def Retained (I R mu j : M) : Prop := ∀ i, i ∈ₘ I ↔ ∃ E, Get R i E ∧ Budget mu E j

theorem D.Retained (I R mu j : α) :
    D fun v : α → M => Retained (v I) (v R) (v mu) (v j) := by
  unfold IU.SmallTests.Retained
  apply D.all
  apply D.iff
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.Budget

def CondList (L R mu j w : M) : Prop := ∃ I n g, Retained I R mu j ∧ n ∈ₘ w ∧ Positive n ∧ Graph L n ∧
    MapTo g n I ∧ InjectiveOn g ∧ (∀ p, p ∈ₘ I → ∃ i, Get g i p) ∧
    ∀ i p E, Get g i p → Get L i E → Get R p E

theorem D.CondList (L R mu j w : α) :
    D fun v : α → M => CondList (v L) (v R) (v mu) (v j) (v w) := by
  unfold IU.SmallTests.CondList
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Retained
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
  apply D.Get

def UnarySlot (L q c mu j w k : M) : Prop := ∃ b T z R, Binary b ∧ PowerOf T k b ∧ EmptySet z ∧ RawList R T q z c w ∧ CondList L R mu j w

theorem D.UnarySlot (L q c mu j w k : α) :
    D fun v : α → M => UnarySlot (v L) (v q) (v c) (v mu) (v j) (v w) (v k) := by
  unfold IU.SmallTests.UnarySlot
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Binary
  apply D.conj
  apply D.PowerOf
  apply D.conj
  apply D.EmptySet
  apply D.conj
  apply D.RawList
  apply D.CondList

end IU.SmallTests
