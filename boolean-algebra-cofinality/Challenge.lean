module

/- SPDX-License-Identifier: Apache-2.0
Adapted from Left to Solve (see NOTICE).
-/

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.PFilter
public import Mathlib.Order.BooleanAlgebra.Set

/-!
# When a cardinal gap admits a countably complete Boolean algebra

For a singular cardinal κ below the first measurable cardinal, suppose
κ < 2^{<κ} < 2^κ. There is a countably complete Boolean algebra of size
2^{<κ} in which every countably complete ultrafilter is principal if
and only if κ has uncountable cofinality.

The two cardinal inequalities and the hypothesis below the first
measurable cardinal are explicit; the theorem does not assert that
such a κ exists.
-/

@[expose] public section

namespace OMA.S_mo_411865

open Cardinal Set

universe u

/-- Existence of joins of countable sequences in the Boolean algebra. -/
def SigmaComplete (B : Type u) [BooleanAlgebra B] : Prop :=
  ∀ f : ℕ → B, ∃ b, IsLUB (Set.range f) b

/-- Every proper ultrafilter closed under countable meets is principal. -/
def HasOnlyPrincipalCCUltrafilters (B : Type u) [BooleanAlgebra B] : Prop :=
  ∀ F : Order.PFilter B, (⊥ : B) ∉ F →
    (∀ b : B, b ∈ F ∨ bᶜ ∈ F) →
    (∀ (f : ℕ → B) (a : B), (∀ n, f n ∈ F) → IsGLB (Set.range f) a → a ∈ F) →
    ∃ p : B, ∀ b : B, b ∈ F ↔ p ≤ b

/-- No powerset of a set of size at most κ has a nonprincipal countably
complete ultrafilter. Equivalently, κ lies below the first measurable cardinal
if a measurable cardinal exists. -/
def BelowFirstMeasurable (κ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, #X ≤ κ → HasOnlyPrincipalCCUltrafilters (Set X)

end OMA.S_mo_411865

open Cardinal OMA.S_mo_411865
open scoped Cardinal

universe u w

/-- The countable-power fixed-point theorem of Comfort and Hager. -/
theorem CardinalGap.countable_power_fixed {B : Type u} [BooleanAlgebra B] [Infinite B]
    (h : SigmaComplete B) : #B ^ ℵ₀ = #B := by
  sorry

/-- Classification for every prescribed singular cardinal satisfying both strict inequalities. -/
theorem CardinalGap.classification {κ : Cardinal.{w}} (hκ : κ.IsSingular)
    (hM : BelowFirstMeasurable κ) (hg : κ < 2 ^< κ) (h2 : 2 ^< κ < 2 ^ κ) :
    (∃ (B : Type w) (_ : BooleanAlgebra B), #B = 2 ^< κ ∧
        SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B) ↔ ℵ₀ < κ.ord.cof := by
  sorry
