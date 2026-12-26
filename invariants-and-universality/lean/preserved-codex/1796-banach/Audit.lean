import ClarksonBanachHost

open Cardinal ClarksonHost

universe u

/- The endpoint must typecheck even with the real inequality expanded
literally on both sides and no auxiliary hypotheses. -/
theorem printed_positive_clause (p : ℝ) (hp : 2 < p) (κ : Cardinal.{u})
    (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧
      (∀ x y : H, ‖(1 / 2 : ℝ) • (x + y)‖ ^ p + ‖(1 / 2 : ℝ) • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
        (∃ S : Set G, Dense S ∧ #↥S ≤ κ) →
        (∀ x y : G, ‖(1 / 2 : ℝ) • (x + y)‖ ^ p + ‖(1 / 2 : ℝ) • (x - y)‖ ^ p ≤
          (‖x‖ ^ p + ‖y‖ ^ p) / 2) → Nonempty (G →ₗᵢ[ℝ] H) :=
  exists_real_banach_host hp hκ hpow

#check printed_positive_clause
#check InvariantsUniversality.ModelHistory.exists_elementarilyUniversal_model
#check InvariantsUniversality.ModelHistory.small_model_containing
#check RationalDiagram.countableLang
#print axioms InvariantsUniversality.ModelHistory.exists_elementarilyUniversal_model
#print axioms InvariantsUniversality.ModelHistory.small_model_containing
#print axioms RationalDiagram.countableLang
#print axioms exists_transfer
#print axioms exists_all_sum
#print axioms dense_rat
#print axioms rational_witness
#print axioms Diagram.norm_tendsto
#print axioms Diagram.same_class
#print axioms Diagram.quotient_card
#print axioms Diagram.quotient_clarkson
#print axioms Diagram.embed
#print axioms realOrbit_rat
#print axioms completionRealSpace
#print axioms clarkson_completion
#print axioms extend_guest
#print axioms rational_host
#print axioms ClarksonHost.exists_real_banach_host
#print axioms printed_positive_clause
