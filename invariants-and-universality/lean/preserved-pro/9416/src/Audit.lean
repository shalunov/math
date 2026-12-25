import Printed

open Set MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

-- Check the public interface with the singleton bit oracle exposed.
example (x y : Tape) : physicalTapeReducesTo x y ↔
    Nat.RecursiveIn ({fun i => Part.some (y i).toNat} : Set (ℕ → Part ℕ))
      (fun i => Part.some (x i).toNat) := Iff.rfl

example (x y : Tape) : actualTapeDegreeSame x y ↔
    physicalTapeReducesTo x y ∧ physicalTapeReducesTo y x := Iff.rfl

example (x y : Tape) : finiteJumpEq exactNativeJump x y ↔
    (∃ n : ℕ, physicalTapeReducesTo x ((exactNativeJump^[n]) y)) ∧
    (∃ m : ℕ, physicalTapeReducesTo y ((exactNativeJump^[m]) x)) := Iff.rfl

example (p q : FreeTwoNames × ℕ) : rawTagged9416Rel p q ↔
    (∃ g : FreeTwo, (fun h => p.1 (g*h)) = q.1) ∧ p.2 = q.2 := Iff.rfl

example (p : FreeTwoNames × ℕ) (n : ℕ) :
    rawTagged9416Forget_actual p n = p.1 (FreeGroup.mk (rawWeakWordAt n)) := rfl

example (y : Tape) :
    let F := {p : FreeTwoNames × ℕ // actualTapeDegreeSame (rawWeakFreeTwoTape p.1) y}
    (∃ f : F → ℕ, Measurable f ∧ ∀ p q, rawTagged9416Rel p.val q.val ↔ f p = f q) ∧
    (∃ f : ℕ → F, Measurable f ∧ ∀ n m, n = m ↔ rawTagged9416Rel (f n).val (f m).val) := by
  let _ : Countable FreeTwo := freeTwoNames_index_countable
  exact rawTagged9416Fibre_both_natural_reductions_actual originalRaw_actualTapeDegreeSame_countable y

example : ¬ ∃ f : RawTagged9416Domain → Tape × ℝ, Measurable f ∧
    ∀ p q, rawTagged9416Rel p q ↔
      actualTapeDegreeSame (f p).1 (f q).1 ∧ (f p).2 = (f q).2 :=
  rawTagged9416_not_base_times_equality actualSteiferNativeRangeCofinality_from_actualDecoder
    actualBorelBinaryDeterminacy_from_pinned_Manthe

#print actualSteiferRangeCofinality
#print BorelBinaryDeterminacy
#check actual_reflection
#check actualFreeTwoToArithmetic_on_every_native_cone
#check rawTagged9416_not_base_times_equality
#check printed_countable_base_smooth_fiber_counterexample_original_raw

#print axioms actualArithmeticEquivalence_equivalence
#print axioms actualArithmeticEquivalence_borel
#print axioms actualArithmeticEquivalence_classes_countable
#print axioms actualCBER_to_binary_F2_from_literal_LN
#print axioms actual_reflection
#print axioms actualFreeTwoToArithmetic_on_every_native_cone
#print axioms rawWeakFreeTwoTape_hits_every_actual_turing_degree
#print axioms rawTagged9416Fibre_both_natural_reductions_actual
#print axioms GaleStewartGame.borel_determinacy
#print axioms actualBorelBinaryDeterminacy_from_pinned_Manthe
#print axioms actualSteiferLogicalChart_large_goodSet
#print axioms actualSteiferNativeRangeCofinality_from_actualDecoder
#print axioms rawTagged9416_not_base_times_equality
#print axioms printed_countable_base_smooth_fiber_counterexample_original_raw
