module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Hyperfiniteness for nilpotent extensions of finitely generated nilpotent groups

The main theorem of the accompanying note. Its statement uses only
Mathlib and Lean definitions. The placeholder is confined to this
challenge module. The independent proof is in Solution.
-/

@[expose] public section

namespace Weiss

/-- A case of Weiss's problem for countable groups. The nilpotent kernel
can have arbitrary rank. Every point is included, and the action need not
be free. The increasing finite-class relations are Borel as subsets of
the product space. -/
theorem nilpotent_extensions {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [Group.IsNilpotent (G ⧸ K)] [Group.FG (G ⧸ K)]
    (h : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ R : ℕ → X → X → Prop,
      (∀ n, Equivalence (R n) ∧ MeasurableSet {p : X × X | R n p.1 p.2} ∧
        ∀ x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y : X, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  sorry

end Weiss
end
