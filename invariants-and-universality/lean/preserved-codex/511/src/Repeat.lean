import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Independent-Classes.tex, ind:thm:class, lines 102–104. -/

namespace IU.Ch5

variable {I : Type*} {A : I → Type*}

/-- Put a copy of item `n` at each position `Nat.pair n k` in its row. -/
def repeatCopies (x : ∀ i, ℕ → A i) (i : I) (j : ℕ) : A i :=
  x i (Nat.unpair j).1

theorem measurable_repeatCopies [∀ i, MeasurableSpace (A i)] :
    Measurable (repeatCopies (A := A)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (Nat.unpair j).1).comp (measurable_pi_apply i)

/-- For isomorphism in each row, the left side compares the sets of isomorphism
types. The right side matches all copies, including their multiplicities. -/
theorem repeatCopies_iff (r : ∀ i, A i → A i → Prop) (x y : ∀ i, ℕ → A i) :
    (∀ i, (∀ n, ∃ m, r i (x i n) (y i m)) ∧ (∀ m, ∃ n, r i (x i n) (y i m))) ↔
    (∀ i, ∃ e : ℕ ≃ ℕ, ∀ n, r i (repeatCopies x i n) (repeatCopies y i (e n))) := by
  constructor
  · intro h i
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice (h i).1
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice (h i).2
    -- As in Chapter 3's private JumpDiagram.permute, the extra coordinate
    -- records the entire source address, so either choice gives an injection.
    let lift (k : ℕ → ℕ) (n : ℕ) := Nat.pair (k (Nat.unpair n).1) n
    have inj (k : ℕ → ℕ) : Function.Injective (lift k) :=
      fun _ _ e => (Nat.pair_eq_pair.mp e).2
    obtain ⟨p, hp, hm⟩ := Function.Embedding.schroeder_bernstein_of_rel (inj f) (inj g)
      (fun n m => r i (repeatCopies x i n) (repeatCopies y i m))
      (fun n => by simpa only [repeatCopies, lift, Nat.unpair_pair] using hf (Nat.unpair n).1)
      (fun m => by simpa only [repeatCopies, lift, Nat.unpair_pair] using hg (Nat.unpair m).1)
    exact ⟨Equiv.ofBijective p hp, hm⟩
  · intro h i
    obtain ⟨p, hp⟩ := h i
    constructor
    · intro n
      refine ⟨(Nat.unpair (p (Nat.pair n 0))).1, ?_⟩
      simpa only [repeatCopies, Nat.unpair_pair] using hp (Nat.pair n 0)
    · intro m
      refine ⟨(Nat.unpair (p.symm (Nat.pair m 0))).1, ?_⟩
      simpa only [repeatCopies, Equiv.apply_symm_apply, Nat.unpair_pair]
        using hp (p.symm (Nat.pair m 0))

end IU.Ch5

#print axioms IU.Ch5.measurable_repeatCopies
#print axioms IU.Ch5.repeatCopies_iff
