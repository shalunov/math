module

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Left to Solve (see NOTICE). Changes: the H2 statement is
inlined, with the composition fixed set expanded, and the declaration renamed.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.ByContra

public section

/-!
# Five crossings for commuting interval maps

Let f and g be commuting continuous self-maps of [0,1]. Assume that their
composition h has at most ten fixed points there. Five strictly increasing
landmarks x₁,...,x₅ are permuted by f as (1 3 5)(2 4) or its inverse, and
by g in the opposite direction. The sign of h(t) - t on the six consecutive
closed intervals cut out by the landmarks is, from left to right, weakly
positive, negative, positive, negative, positive, negative. Equality is
permitted throughout. Then the two maps have a common fixed point.

Only the first five positive indices of the strictly increasing sequence x
are used. A word lists images of those ranks starting with rank 1; its
zero-based lookup and index-of operations give the permutation and inverse.
Both allowed words permute 1 through 5, so no out-of-range default is used.
-/

open Set

/-- The five-crossing case of the composition fixed-point problem, for both orientations. -/
theorem Boyce.five_crossings :
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) →
    ({x | x ∈ Icc (0 : ℝ) 1 ∧ f (g x) = x} : Set ℝ).Finite →
    ({x | x ∈ Icc (0 : ℝ) 1 ∧ f (g x) = x} : Set ℝ).ncard ≤ 10 →
    ∀ word ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ)), ∀ x : ℕ → ℝ, StrictMono x →
      (∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Icc (0:ℝ) 1 ∧
        f (x j) = x (word.getD (j-1) 0) ∧ g (x j) = x (word.idxOf j + 1)) →
      (∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 5) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  sorry
