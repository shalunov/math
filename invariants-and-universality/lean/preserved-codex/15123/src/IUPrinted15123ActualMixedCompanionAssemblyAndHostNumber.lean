import IUPrinted15123ActualMixedCompanionFromFiniteUnionOfComponentTheories
import IUPrinted15123ActualComponentCardinalBoundsFromUnrestrictedCompanions
import IUPrinted15123ActualExistentialSentenceSeparatesDistinctMaximalComponents

/-!
Exact mixed-companion assembly from the real single-component theorem
outputs. The remaining single-component axiomatization and extension
are inputs, not proved by this assembly. The ordinary numerical arm
has its own independent proof.
-/

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)] [Finite σ.Op]

variable (T : MaximalProfileClasses (σ:=σ) A → σ.actualFirstOrderLanguage.Theory)

/-- The true component axiomatization on the old native operations. -/
def ActualComponentTheoriesAxiomatizeEC : Prop :=
  ∀ (p : MaximalProfileClasses (σ:=σ) A) (G : Type u) [AlgebraOf σ G],
    FirstOrder.Language.Theory.Model G (T p) ↔
      ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) G

/-- Completeness is not imposed on the mixed theory. This is the
model-completeness (elementarity of actual embeddings) of each component. -/
def ActualComponentTheoriesModelComplete : Prop :=
  ∀ (p : MaximalProfileClasses (σ:=σ) A) (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y],
    FirstOrder.Language.Theory.Model X (T p) → FirstOrder.Language.Theory.Model Y (T p) →
    ∀ f : σ.actualFirstOrderLanguage.Embedding X Y,
      ∃ e : σ.actualFirstOrderLanguage.ElementaryEmbedding X Y, ∀ x, e x = f x

theorem maximal_components_model_complete_of_actual_theories
    (hT : ActualComponentTheoriesAxiomatizeEC A T)
    (hMC : ActualComponentTheoriesModelComplete A T) :
    MaximalComponentsModelComplete (σ:=σ) A := by
  intro p X Y _ _ hX hY f hf
  exact hMC p X Y ((hT p X).mpr hX) ((hT p Y).mpr hY) (asProfileLanguageEmbedding f hf)

theorem actual_mixed_companion_extends_every_original_model
    (hT : ActualComponentTheoriesAxiomatizeEC A T)
    (hExt : MaximalComponentsUnrestrictedEnlargement A T)
    (X : Type u) [AlgebraOf σ X] (hX : IsMixedResidual (σ:=σ) A X) :
    ∃ (Y : Type u) (aY : AlgebraOf σ Y),
      @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage Y
          (@actualFirstOrderStructure σ Y aY) (actualMixedCompanionOfComponentTheories A T) ∧
      ∃ f : @Hom σ X Y _ aY, Function.Injective f.toFun := by
  obtain ⟨p,hp⟩ := mixed_has_maximal_profile A hX
  obtain ⟨Y,aY,hY,f,hf⟩ := hExt p X hp
  let _ : AlgebraOf σ Y := aY
  have hE : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) Y := (hT p Y).mp hY
  have hM : ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) Y := by
    apply (mixed_ec_iff_unique_maximal_component A Y).mpr
    refine ⟨p,hE,?_⟩
    intro q hQ
    let idHom : Hom σ Y Y := {toFun := id, preserves := fun _ _ => rfl}
    exact no_embedding_between_distinct_maximal_components A hQ hE.1 idHom (fun _ _ h => h)
  exact ⟨Y,aY,(actualMixedCompanionOfComponentTheories_models_iff_ec A T hT Y).mpr hM,f,hf⟩

theorem actual_mixed_companion_is_model_complete
    (hT : ActualComponentTheoriesAxiomatizeEC A T)
    (hMC : ActualComponentTheoriesModelComplete A T)
    (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : FirstOrder.Language.Theory.Model X (actualMixedCompanionOfComponentTheories A T))
    (hY : FirstOrder.Language.Theory.Model Y (actualMixedCompanionOfComponentTheories A T))
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    ∃ e : σ.actualFirstOrderLanguage.ElementaryEmbedding X Y, ∀ x, e x = f.toFun x :=
  mixed_ec_embeddings_are_elementary A (maximal_components_model_complete_of_actual_theories A T hT hMC)
    ((actualMixedCompanionOfComponentTheories_models_iff_ec A T hT X).mp hX)
    ((actualMixedCompanionOfComponentTheories_models_iff_ec A T hT Y).mp hY) f hf

theorem actual_mixed_companion_same_universal_sentences
    (hT : ActualComponentTheoriesAxiomatizeEC A T)
    (hExt : MaximalComponentsUnrestrictedEnlargement A T)
    (φ : σ.actualFirstOrderLanguage.Sentence) (hφ : φ.IsUniversal) :
    (∀ (X : Type u) [AlgebraOf σ X], IsMixedResidual (σ:=σ) A X → FirstOrder.Language.Sentence.Realize X φ) ↔
    (∀ (X : Type u) [AlgebraOf σ X],
      FirstOrder.Language.Theory.Model X (actualMixedCompanionOfComponentTheories A T) →
      FirstOrder.Language.Sentence.Realize X φ) := by
  constructor
  · intro h X _ hX
    exact h X ((actualMixedCompanionOfComponentTheories_models_iff_ec A T hT X).mp hX).1
  · intro h X _ hX
    obtain ⟨Y,aY,hY,f,hf⟩ := actual_mixed_companion_extends_every_original_model A T hT hExt X hX
    let _ : AlgebraOf σ Y := aY
    let e := asProfileLanguageEmbedding f hf
    change FirstOrder.Language.BoundedFormula.Realize φ (default : Empty→X) (default : Fin 0→X)
    apply hφ.realize_embedding e
    have eEmpty : e ∘ (default : Empty→X) = (default : Empty→Y) := by
      funext a
      exact a.elim
    have eZero : e ∘ (default : Fin 0→X) = (default : Fin 0→Y) := by
      funext i
      exact i.elim0
    rw [eEmpty,eZero]
    exact h Y hY

/-- Exact host-cost conclusion once the actual single-generator companion
construction is supplied. This declaration alone is not that construction. -/
theorem printed_mixed_companion_host_number_15_12_3_of_single_generator_theorems
    (hT : ActualComponentTheoriesAxiomatizeEC A T)
    (hExt : MaximalComponentsUnrestrictedEnlargement A T)
    (hMC : ActualComponentTheoriesModelComplete A T)
    {E : Set (Equation σ)} (hA : ∀ i,ModelsEquations E (A i))
    (hCM : EquationsCongruenceModular E (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (MixedElementaryHostCosts (σ:=σ) A «λ» κ)
      (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) :=
  printed_mixed_elementary_host_number_15_12_3_of_actual_component_companions A hA hCM
    (maximal_components_same_bound_of_actual_theories A T hT hExt)
    (maximal_components_model_complete_of_actual_theories A T hT hMC)
    «λ» κ hlam hlamκ

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
