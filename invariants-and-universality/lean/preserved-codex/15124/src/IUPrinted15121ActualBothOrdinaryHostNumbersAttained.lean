import IUPrinted15121ActualAbelianOrdinaryHostNumberOne
import IUPrinted15121ActualSmallBooleanCoverSkeletonAndAttainedHostMinimum

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

/-- Equality is the zero congruence in this concrete representation.
The host number is one in that case, otherwise the exact Boolean
minimum at the same two independently bounded cardinal parameters. -/
def printedOrdinaryHostNumber15121 {σ : Signature.{v}} (A : Type u) [AlgebraOf σ A]
    («λ» κ : Cardinal.{u}) : Cardinal.{u} :=
  if ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b
  then 1 else sInf (BooleanHostCosts «λ» κ)

/-- Both original ordinary clauses of §15.12.1, including actual
attainment of both minima. No elementary-model assertion is bundled
into this theorem. -/
theorem printed_ordinary_host_numbers_15_12_1_of_original_modular_variety
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (ResidualHostCosts (σ := σ) A «λ» κ) (printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ) ∧
    IsLeast (BooleanPowerHostCosts (σ := σ) A «λ» κ) (printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ) := by
  classical
  by_cases hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b
  · rw [printedOrdinaryHostNumber15121,ite_eq_left hδ]
    exact (ActualAffineCoefficient.printed_abelian_boolean_and_residual_host_minimum
      hA hT hδ «λ» κ hlam hlamκ).symm
  · rw [printedOrdinaryHostNumber15121,ite_eq_right hδ]
    have hpair : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b := by
      by_contra hn
      apply hδ
      intro a b hab
      exact Classical.byContradiction (fun hne => hn ⟨a,b,hab,hne⟩)
    have hm := booleanHostCosts_minimum_attained «λ» κ hlamκ
    exact ⟨by rwa [printed_nonabelian_residual_host_costs T hA hT hpair «λ» κ hlam hlamκ],
      by rwa [printed_nonabelian_boolean_power_host_costs T hA hT hpair «λ» κ hlam hlamκ]⟩

theorem printed_ordinary_host_numbers_15_12_1_numeric
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    sInf (ResidualHostCosts (σ := σ) A «λ» κ) = printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ ∧
    sInf (BooleanPowerHostCosts (σ := σ) A «λ» κ) = printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ :=
  let h := printed_ordinary_host_numbers_15_12_1_of_original_modular_variety T hA hT «λ» κ hlam hlamκ
  ⟨h.1.csInf_eq,h.2.csInf_eq⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.printed_ordinary_host_numbers_15_12_1_of_original_modular_variety
#print axioms InvariantsUniversality.ResidualDetector.printed_ordinary_host_numbers_15_12_1_numeric
