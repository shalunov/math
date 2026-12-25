import ClassifiableCountable
import ClassifiableObstruction

namespace InvariantsUniversality.HomogeneousHost
open MeasureTheory

/-- Corollary 3.5.4, Weak compactness for classifiable bases.
Weak compactness is the literal two-color self-arrow. -/
theorem pins_classifiable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (cls : Scott.Classifiable F) (inf : Infinite (Quotient F)) :
    (BorelHostArrow (hostJump F) (hostJump F) ↔ Countable (Quotient F)) ∧
    (Countable (Quotient F) →
      BorelHostArrow (hostJump F) F ∧ BorelHostArrow (hostJump F) (hostPower F)) := by
  refine ⟨⟨fun h => ?_,fun _ => (countable_classifiable_case F mF).2.2.1⟩,
    fun _ => (countable_classifiable_case F mF).2.2.2⟩
  by_contra many
  exact uncountable_jump_not_weakly_compact F mF cls many h

#check pins_classifiable
#print axioms pins_classifiable
end InvariantsUniversality.HomogeneousHost
