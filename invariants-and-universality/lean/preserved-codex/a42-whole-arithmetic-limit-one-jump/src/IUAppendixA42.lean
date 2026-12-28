/-
Invariants and Universality, Edition XI, p. 421.
Theorem A.4.2 (One jump above the finite jumps), equation (A.9).
Source label edxi:jump:main.
-/
import IU42Dichotomy
import IU42Numbering
import IU42FixedTriple

set_option autoImplicit false
noncomputable section
namespace IUA42

/-- Theorem A.4.2. The comparison at each n is existential on its own
cone. The trace is inside the quantifier over the input real. -/
theorem appendix_A_4_2 (F : Tape → Tape) (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n : ℕ, MartinLE (iter n) F) :
    (∃ a, ∀ x, Red a x → ∃ s : ℕ → ℕ, ComputableIn (bits (J (F x))) s ∧
      ∀ n j k, j ≤ n → phi (F x) (s n) (Nat.pair j k) = Part.some (iter j x k).toNat) ∧
    MartinLE A (J ∘ F) ∧ (¬ MartinLE F A → MartinLT A (J ∘ F)) :=
  arithmetic_limit_one_jump F hF hi hf

theorem comparable_case {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hn : ¬ MartinLE F A) (hl : MartinLE A F) :
    OnCone fun x => Red (A x) (F x) ∧ ¬ Red (F x) (A x) :=
  OnCone.and hl ((noncomparison hF hi).2.mp hn)

end IUA42

#print axioms IUA42.appendix_A_4_2
