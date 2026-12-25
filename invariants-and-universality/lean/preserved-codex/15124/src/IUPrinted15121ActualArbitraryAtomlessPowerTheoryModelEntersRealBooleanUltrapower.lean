import IUPrinted15121ActualFiniteNamedElementaryDiagramEmbedsInUltrapower
import IUPrinted15121ActualUltrapowerBooleanPowerNativeOperationEquivalence

open Filter FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B₀ G : Type u} [AlgebraOf σ A] [AlgebraOf σ G]
  [Finite A] [Nonempty A] [BooleanAlgebra B₀] [Nontrivial B₀]

/-- The actual first step of the printed enlargement: any model of
the original atomless-power theory embeds elementarily into the native
power on the corresponding Boolean ultrapower of its fixed base B₀. -/
theorem actual_atomless_power_theory_elementarily_embeds_in_boolean_ultrapower
    (hB₀ : ∀ b : B₀, ¬ IsAtom b)
    (hG : G ⊨ σ.actualFirstOrderLanguage.completeTheory (BooleanPower B₀ A)) :
    ∃ U : Ultrafilter (G → BooleanPower B₀ A),
      (∀ b : Germ (U : Filter (G → BooleanPower B₀ A)) B₀, ¬ IsAtom b) ∧
      Nonempty (G ↪ₑ[σ.actualFirstOrderLanguage]
        BooleanPower (Germ (U : Filter (G → BooleanPower B₀ A)) B₀) A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let a₀ : A := Classical.choice ‹Nonempty A›
  let _ : Nonempty (BooleanPower B₀ A) := ⟨LocallyConstant.const (StonePoint B₀) a₀⟩
  have hEq : G ≅[σ.actualFirstOrderLanguage] BooleanPower B₀ A :=
    Language.elementarilyEquivalent_iff.2 (fun φ => by
      refine ⟨fun htrue => ?_, fun htrue => hG.realize_of_mem φ htrue⟩
      by_contra hfalse
      exact (Language.Sentence.realize_not G).1
        (hG.realize_of_mem φ.not ((Language.Sentence.realize_not (BooleanPower B₀ A)).2 hfalse))
        htrue)
  obtain ⟨U,⟨e⟩⟩ := actual_elementary_diagram_embeds_in_ultrapower hEq
  let E := BooleanPower.actualUltrapowerBooleanPower_firstOrderEquiv (σ := σ) (A := A) (B := B₀) U
  exact ⟨U,actualBooleanUltrapower_atomless U hB₀,⟨E.toElementaryEmbedding.comp e⟩⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_atomless_power_theory_elementarily_embeds_in_boolean_ultrapower
