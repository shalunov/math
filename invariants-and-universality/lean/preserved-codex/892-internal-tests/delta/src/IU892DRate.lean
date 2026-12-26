import IU892DUnaryPred

/-! A common reciprocal sampling rate for the budget. It is chosen before the level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def BelowHalf (q j : M) : Prop := (∃ t o, Binary t ∧ One o ∧ RatLess t q o j) ∧ ∃ y, y ∈ₘ q ∧ Positive y

theorem D.BelowHalf (q j : α) :
    D fun v : α → M => BelowHalf (v q) (v j) := by
  unfold IU.SmallTests.BelowHalf
  apply D.conj
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Binary
  apply D.conj
  apply D.One
  apply D.RatLess
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.Positive

def Rate (q d w : M) : Prop := q ∈ₘ w ∧ ∃ j, Succ j d ∧ BelowHalf q j ∧ ∀ r, r ∈ₘ q → ¬ BelowHalf r j

theorem D.Rate (q d w : α) :
    D fun v : α → M => Rate (v q) (v d) (v w) := by
  unfold IU.SmallTests.Rate
  apply D.conj
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.BelowHalf
  apply D.all
  apply D.imp
  apply D.atom
  apply D.neg
  apply D.BelowHalf

def UnaryPlan (L d k c mu w : M) : Prop := ∃ q j, Rate q d w ∧ Succ j d ∧ UnarySlot L q c mu j w k

theorem D.UnaryPlan (L d k c mu w : α) :
    D fun v : α → M => UnaryPlan (v L) (v d) (v k) (v c) (v mu) (v w) := by
  unfold IU.SmallTests.UnaryPlan
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Rate
  apply D.conj
  apply D.Succ
  apply D.UnarySlot

end IU.SmallTests
