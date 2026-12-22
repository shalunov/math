module
public import StrictHyperplane14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone

/-- All remaining GoodCone inputs have simultaneously (i) ambient rank
at least four, (ii) additive span of codimension at least two, (iii) span
not defined over the rational numbers, and (iv) a rational two-row map
of rank <2 on that span. This is an equivalence for the original goal;
there is no strengthening of the hypotheses on the final theorem. -/
theorem goodCone_iff_remaining : GoodCone ↔
    ∀ {d : ℕ} (_ : 2 ≤ d) {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))},
      finrank ℂ (Submodule.span ℂ X) ≤ d →
      (¬ ∃ (r : ℕ) (C : Rows r (d+2)), Indep C ∧ (integralRows C).ker = Submodule.span ℂ X) →
      (∃ A : Rows 2 (d+2), Indep A ∧ (Submodule.span ℂ X).map (integralRows A) ≠ ⊤) →
      Surface V → Strict V → Request V R → FiberModel V R W → InitialComponent V X →
      FiberTest W X → GoodDirection W X := by
  constructor
  · intro h d _ V W R X _ _ _
    exact h
  · intro h
    apply goodCone_iff_from_four.mpr
    intro n hn V W R X s st rq fib init test
    obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
    by_cases rational : ∃ (r : ℕ) (C : Rows r (d+2)), Indep C ∧ (integralRows C).ker = Submodule.span ℂ X
    · obtain ⟨_,C,ind,eq⟩ := rational
      exact goodCone_rational_span fib init test C ind eq
    by_cases unusual : ∃ A : Rows 2 (d+2), Indep A ∧ (Submodule.span ℂ X).map (integralRows A) ≠ ⊤
    swap
    · apply goodCone_rank_two fib init
      intro A hi
      by_contra no
      exact unusual ⟨A,hi,no⟩
    have dim := Submodule.finrank_le (Submodule.span ℂ X)
    simp at dim
    by_cases low : finrank ℂ (Submodule.span ℂ X) ≤ d
    · exact h (by omega) low rational unusual s st rq fib init test
    rcases (show finrank ℂ (Submodule.span ℂ X) = d+1 ∨ finrank ℂ (Submodule.span ℂ X) = d+2 by omega) with eq|eq
    · exact goodCone_hyperplane fib init test eq
    · exact goodCone_spanning fib init (Submodule.eq_top_of_finrank_eq (by simpa using eq))

end EAC.ResultI.StrictCone
end
