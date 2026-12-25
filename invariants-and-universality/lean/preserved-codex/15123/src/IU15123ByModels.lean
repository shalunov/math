import IUPrinted15123ActualMixedProfileOrdinaryAndElementaryHostNumbers

/-! The numerical statement in the language of the actual companion.
Change the description of the host and guest classes using the proved
equivalence with mixed existential closure. The rosters, size bounds
and elementary embeddings are unchanged. -/
open FirstOrder
open scoped Cardinal
namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section
variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m → Type u) [∀ i, AlgebraOf σ (A i)] [∀ i, Finite (A i)]
variable [∀ i, Nonempty (A i)] [Finite σ.Op]

def mixedTheoryHostCosts («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {b | ∃ (J : Type u) (H : J → Type u) (s : ∀ j, AlgebraOf σ (H j)), letI := s
    #J = b ∧ (∀ j, H j ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A ∧ #(H j) ≤ κ) ∧
      ∀ (G : Type u) [AlgebraOf σ G], G ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A →
        #G ≤ «λ» → ∃ j, Nonempty (σ.actualFirstOrderLanguage.ElementaryEmbedding G (H j))}

theorem mixedTheoryHostCosts_eq («λ» κ : Cardinal.{u}) :
    mixedTheoryHostCosts (σ:=σ) A «λ» κ = MixedElementaryHostCosts (σ:=σ) A «λ» κ := by
  ext b
  constructor
  · rintro ⟨J,H,s,hJ,hH,hcover⟩
    let := s
    let F : J → MixedECModel (σ:=σ) A := fun j =>
      { Carrier := H j
        instAlgebra := s j
        closed := (actualPrintedMixedCompanionTheory_models_iff_ec (σ:=σ) A _).mp (hH j).1 }
    exact ⟨J,F,hJ,fun j => (hH j).2,fun G _ hG hg =>
      hcover G ((actualPrintedMixedCompanionTheory_models_iff_ec (σ:=σ) A G).mpr hG) hg⟩
  · rintro ⟨J,H,hJ,hH,hcover⟩
    exact ⟨J,fun j => (H j).Carrier,fun j => (H j).instAlgebra,hJ,
      fun j => ⟨(actualPrintedMixedCompanionTheory_models_iff_ec (σ:=σ) A _).mpr
        (H j).closed,hH j⟩,
      fun G _ hG hg =>
        hcover G ((actualPrintedMixedCompanionTheory_models_iff_ec (σ:=σ) A G).mp hG) hg⟩

theorem printed_mixed_profile_host_numbers_by_models
    {E : Set (Equation σ)} (hA : ∀ i, ModelsEquations E (A i))
    (hCM : EquationsCongruenceModular E (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : ℵ₀ ≤ «λ») (hbound : «λ» ≤ κ) :
    IsLeast (MixedResidualHostCosts (σ:=σ) A «λ» κ)
      (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) ∧
    IsLeast (mixedTheoryHostCosts (σ:=σ) A «λ» κ)
      (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) := by
  rw [mixedTheoryHostCosts_eq]
  exact printed_mixed_profile_host_numbers_15_12_3_exact A hA hCM «λ» κ hlam hbound

#print IsMixedResidual
#print ProfileDominates
#print ProfileClasses
#print MaximalProfileClasses
#print maximalProfilePrintedCost
#print MixedResidualCoverFamily
#print mixedTheoryHostCosts
#print actualPrintedMixedCompanionTheory
#check @printed_mixed_profile_host_numbers_15_12_3_exact
#check @actualPrintedMixedCompanionTheory_models_iff_ec
#check @actualPrintedMixedCompanionTheory_same_universal_consequences
#check @actualPrintedMixedCompanionTheory_model_complete
#check @printed_mixed_profile_host_numbers_by_models
#print axioms printed_mixed_profile_host_numbers_15_12_3_exact
#print axioms actualPrintedMixedCompanionTheory_models_iff_ec
#print axioms actualPrintedMixedCompanionTheory_same_universal_consequences
#print axioms actualPrintedMixedCompanionTheory_model_complete
#print axioms mixedTheoryHostCosts_eq
#print axioms printed_mixed_profile_host_numbers_by_models
end
end InvariantsUniversality.ResidualDetector.MixedProfiles
