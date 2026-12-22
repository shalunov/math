module

public import SubdivisionEvenGeometry

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Edition VII, the root calculation and its even-length geometry. The
statement includes the actual subdivision relation to the same length-one
guests, rather than allowing unrelated test families for different lengths. -/
def FullRootCalculation : Prop :=
  ∀ (κ : Cardinal.{u}), κ.IsSingular →
  ∀ (S : Set Cardinal.{u}),
    (∀ i ∈ S, ℵ₀ ≤ i) →
    (∀ i ∈ S, i < κ) →
    (∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i) →
    (∀ d < κ, ∃ i ∈ S, d ≤ i) →
    ∃ (J : Type u) (e : J ≃ S)
      (P : ℕ → Tuple (fun i : J => (e i).1) → PointedCode κ),
      RootedInducedResult (P 1) ∧
      UnrootedJoint false (P 1) (Order.cof (Tuple (fun i : J => (e i).1))) ∧
      (∀ L : ℕ, 0 < L →
        RootedIsoCount (P L) ∧
        UnrootedJoint true (P L) (Order.cof (Tuple (fun i : J => (e i).1)))) ∧
      (∀ n X, PointedSubdivOf (P 1 X) (P (n+2) X) n) ∧
      (∀ n : ℕ, Even (n+2) → ∀ X,
        BipartiteWitness (P (n+2) X).base.graph ∧
        ExactGirth (P (n+2) X).base.graph (3*(n+2)) ∧
        TwoEarlierOrder (P (n+2) X).base.graph)

end IU.Root
