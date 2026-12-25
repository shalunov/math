import Iterates
import VirtualCodes
import CountableSmooth

open Set Cardinal
open InvariantsUniversality.HomogeneousHost
namespace Pins
universe u x

/-- Invariants and Universality, §3.5.2, pins:weak, "Exact growth at a jump".
The forcing universe is independent of the universe of the standard Borel space. -/
theorem printed_pins_weak {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    (ℵ₀ ≤ vCard.{u,x} F →
      vCard.{u,x} (jump F) = 2 ^ vCard.{u,x} F ∧
      uCard.{u,x} (jump F) = vCard.{u,x} F ∧ uCard.{u,x} F ≤ vCard.{u,x} F) ∧
    (ℵ₀ < vCard.{u,x} F →
      pinCard.{u,x} (jump F) = Order.succ (vCard.{u,x} F)) ∧
    (uCard.{u,x} F < vCard.{u,x} F → ¬ BorelHostArrow (jump F) (jump F)) ∧
    (GroundOn.{u,x} F univ → Uncountable (Quotient F) →
      ¬ BorelHostArrow (jump F) (jump F)) ∧
    (Infinite (Quotient F) → ∀ n : ℕ, 2 ≤ n →
      ¬ BorelHostArrow (iterateJump F mF n).rel (iterateJump F mF n).rel) :=
  ⟨exact_growth mF, exact_pin mF, weak_failure mF, pinned_uncountable mF,
    iterate_failure mF⟩

end Pins
#check Pins.printed_pins_weak
#print axioms Pins.printed_pins_weak
