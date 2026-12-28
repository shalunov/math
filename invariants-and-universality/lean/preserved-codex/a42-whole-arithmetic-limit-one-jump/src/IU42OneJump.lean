/-
Edition XI, Theorem A.4.2 (printed page 421). The arithmetic-limit one-jump bound.
The tower in this file is the effective sum of the finite iterates of
the ordinary diagonal jump. Every finite comparison is a separate
Martin comparison. No simultaneous system of indices is an input.
-/
import IU42ConeBound

set_option autoImplicit false
noncomputable section
namespace IUA42

/-- The trace clause with its cone and quantifiers displayed. -/
theorem tower_selector {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n, MartinLE (iter n) F) :
    ∃ a, ∀ x, Red a x → ∃ s : ℕ → ℕ, ComputableIn (bits (J (F x))) s ∧
      ∀ n j k, j ≤ n → phi (F x) (s n) (Nat.pair j k) = Part.some (iter j x k).toNat := by
  obtain ⟨a,ha⟩ := finite_base hf
  obtain ⟨d,b,hb,hd⟩ := cone_bound (ha.cost_borel hF) (ha.cost_bounded hi)
  obtain ⟨u,hu,hu'⟩ := upper2 a d
  refine ⟨u,fun x hx => ?_⟩
  have hdx := red_trans hu' hx
  exact ha.point (red_trans hu hx) (lower hdx hb) (hd x hdx)

/-- Weak comparison in the Martin preorder. -/
theorem one_jump_le {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n, MartinLE (iter n) F) : MartinLE A (J ∘ F) := by
  have h : OnCone fun x => Trace x (F x) := tower_selector hF hi hf
  exact h.imp fun _ ht => ht.reduces

/-- Strict comparison under precisely the printed noncomparison hypothesis. -/
theorem one_jump_lt {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n, MartinLE (iter n) F) (hnot : ¬ MartinLE F A) :
    MartinLT A (J ∘ F) := by
  refine ⟨one_jump_le hF hi hf,?_⟩
  rintro ⟨d,hd⟩
  exact hnot ⟨d,fun x hx => red_trans (le_J (F x)) (hd x hx)⟩

/-- Full numbered result, trace together with both comparisons. -/
theorem arithmetic_limit_one_jump (F : Tape → Tape) (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n : ℕ, MartinLE (iter n) F) :
    (∃ a, ∀ x, Red a x → ∃ s : ℕ → ℕ, ComputableIn (bits (J (F x))) s ∧
      ∀ n j k, j ≤ n → phi (F x) (s n) (Nat.pair j k) = Part.some (iter j x k).toNat) ∧
    MartinLE A (J ∘ F) ∧ (¬ MartinLE F A → MartinLT A (J ∘ F)) :=
  ⟨tower_selector hF hi hf,one_jump_le hF hi hf,one_jump_lt hF hi hf⟩

end IUA42

#print axioms IUA42.arithmetic_limit_one_jump
