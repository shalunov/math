module
public import StrictLineDirection14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone

/-- The exact unresolved ordinary good-cone cases have no nonzero rational
direction anywhere in the additive span (a stronger restriction than just
being a nonrational span), codimension at least two and a deficient
rational two-row quotient. -/
theorem goodCone_iff_without_rational_direction : GoodCone ↔
    ∀ {d : ℕ} (_ : 2 ≤ d) {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))},
      finrank ℂ (Submodule.span ℂ X) ≤ d →
      (∀ u : Row (d+2), liftInteger u ∈ Submodule.span ℂ X → u=0) →
      (∃ A : Rows 2 (d+2), Indep A ∧ (Submodule.span ℂ X).map (integralRows A) ≠ ⊤) →
      Surface V → Strict V → Request V R → FiberModel V R W → InitialComponent V X →
      FiberTest W X → GoodDirection W X := by
  constructor
  · intro h d _ V W R X _ _ _
    exact h
  · intro h
    apply goodCone_iff_remaining.mpr
    intro d big V W R X low _ deficient surface st req fib init test
    by_cases dir : ∃ u : Row (d+2), u ≠ 0 ∧ liftInteger u ∈ Submodule.span ℂ X
    · obtain ⟨u,un,hu⟩ := dir
      exact goodCone_rational_direction fib init test u un hu
    · exact h big low (fun u hu => by by_contra ne; exact dir ⟨u,ne,hu⟩) deficient surface st req fib init test

end EAC.ResultI.StrictCone
end
