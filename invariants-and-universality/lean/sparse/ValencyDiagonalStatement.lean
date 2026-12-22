module

public import ValencyDiagonal

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Edition VII uni:val:diagonal, together with its exact quantitative
lower bound for arbitrary size-at-most-κ host families. -/
def ValencyDiagonalStatement : Prop :=
  (∀ (κ : Cardinal.{u}), κ.IsSingular → ∀ (S : Set Cardinal.{u}),
    (∀ i ∈ S, ℵ₀ ≤ i) →
    (∀ i ∈ S, i < κ) →
    (∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i) →
    (∀ d < κ, ∃ i ∈ S, d ≤ i ∧ 1 < ordinaryHostNumber i) →
    ∃ (J : Type u) (e : J ≃ S), κ < Order.cof (Tuple (fun j : J => (e j).1))) ∧
  (∀ (κ : Cardinal.{u}), κ.IsSingular → ∀ c ≤ κ, ArbitraryValencyCover κ c →
    ∃ d < κ, ∀ b, d ≤ b → b < κ → ordinaryHostNumber b = 1) ∧
  (∀ (κ : Cardinal.{u}), κ.IsSingular → ∀ (S : Set Cardinal.{u}),
    (∀ i ∈ S, ℵ₀ ≤ i) →
    (∀ i ∈ S, i < κ) →
    (∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i) →
    (∀ d < κ, ∃ i ∈ S, d ≤ i) →
    ∃ (J : Type u) (e : J ≃ S), ∀ c : Cardinal.{u},
      ArbitraryValencyCover κ c → rootLoss κ (Order.cof (Tuple (fun j : J => (e j).1))) ≤ c)

end IU.Root
