import IU15121CanonicalCategoricity

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v

/-- Theorem 15.12.1. Both ordinary classes and each of the two complete
theories attain the same host number at the two given cardinal bounds.
Only the countable-model conclusions require a nontrivial generator. -/
theorem printed_main_15_12_1
    {σ : Signature.{v}} [Finite σ.Op]
    {A B₀ : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]
    [BooleanAlgebra B₀] [Nontrivial B₀]
    (hB : ∀ b : B₀, ¬ IsAtom b)
    (hBc : #B₀ ≤ ℵ₀)
    (E : Set (Equation σ))
    (hA : ModelsEquations E A)
    (hE : EquationsCongruenceModular E A)
    (lam κ : Cardinal.{u})
    (hl : ℵ₀ ≤ lam) (hk : lam ≤ κ) :
    let d := printedOrdinaryHostNumber15121 (σ := σ) A lam κ
    IsLeast (ResidualHostCosts (σ := σ) A lam κ) d ∧
    IsLeast (BooleanPowerHostCosts (σ := σ) A lam κ) d ∧
    ∀ T : σ.actualFirstOrderLanguage.Theory,
      AtomicTest.Canonical σ A B₀ T →
      T.IsComplete ∧
      IsLeast (ActualElementaryModelHostCosts T lam κ) d ∧
      (Nontrivial A →
        (∃ M : FirstOrder.Language.Theory.ModelType.{v,0,u} T,
          #M = ℵ₀) ∧
        (ℵ₀ : Cardinal.{u}).Categorical T) := by
  obtain ⟨hr, hp⟩ :=
    printed_ordinary_host_numbers_15_12_1_of_original_modular_variety E hA hE lam κ hl hk
  refine ⟨hr, hp, ?_⟩
  intro T ht
  refine ⟨AtomicTest.canonical_complete ht, ?_,
    AtomicTest.canonical_countably_infinite_and_categorical hB hBc ht⟩
  rcases ht with rfl | rfl
  · exact printed_native_companion_elementary_minimum_15_12_1 E hA hE lam κ hl hk
  · exact printed_atomless_theory_host_minimum_15_12_1 hB hBc E hA hE lam κ hl hk

-- Keep the companion interface at the full generality of the original declarations.
alias printed_companion_cofinal_15_12_1 := actual_native_companion_cofinal
alias printed_companion_models_iff_ec_15_12_1 := actual_native_companion_models_iff_ec
alias printed_companion_model_complete_15_12_1 := actual_native_companion_model_complete

#print axioms printed_main_15_12_1
#print axioms printed_companion_cofinal_15_12_1
#print axioms printed_companion_models_iff_ec_15_12_1
#print axioms printed_companion_model_complete_15_12_1

end InvariantsUniversality.ResidualDetector
