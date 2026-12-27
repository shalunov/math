import ChartFair874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

/-- The actual nonempty row case, with the positive-outside and closed-mass
quantifiers expanded. No sampler, invariance, or regularity hypotheses are
needed on the internal event. -/
theorem nonempty_sections {M : Sets.{u}} (z : ZF M) (ad : IU874.AD M)
    {C I Z E F : M.obj}
    (hc : maps M M.omega M.two C) (hi : finite M I) (ne : ∃ i, M.mem i I)
    (hz : maps M I C Z) (q : ∀ w, M.mem w F ↔ M.mem w Z ∧ ¬ M.mem w E) :
    ∃ U T, OpenEvent M C I U ∧ KF M T ∧ (∃ t, M.mem t T) ∧
      (∀ n, M.mem n M.omega → ∀ A X H S,
        IU874.Level M C I U n A X → (∀ x, M.mem x H ↔ M.mem x X ∧ ¬ M.mem x A) →
        product M H T S → M.AtMost X S) ∧
      ((∀ x, M.mem x Z → ¬ M.mem x U → M.mem x E) ∨
       (∀ x, M.mem x Z → ¬ M.mem x U → M.mem x F)) := by
  obtain ⟨μ,⟨_,h,_⟩,_⟩ := donor_identity (B:=carrier z) z ad hc
  exact finite_closed_alternative (B:=carrier z) z ad hi ne hc hz h q

#print axioms nonempty_sections
end IU874.Link
