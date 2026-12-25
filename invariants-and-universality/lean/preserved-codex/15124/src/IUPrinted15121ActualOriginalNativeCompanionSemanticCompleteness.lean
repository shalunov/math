import IUPrinted15121ActualNativeNonemptyCompanionExistsAndModelComplete
import IUPrinted15121ActualPrimitiveMatrixTransportAndResidualJointEmbedding
import IUPrinted15121ActualCompactnessSameUniverseWithOriginalNamedConstants
import IUPrinted15123ActualSameBoundOriginalLanguageLöwenheimSkolemCut

open FirstOrder

namespace InvariantsUniversality.ResidualDetector.ActualCompanionCompleteness

universe u v w
noncomputable section

variable {σ : Signature.{v}} {A X Y : Type u} [AlgebraOf σ A]

theorem actualNativeCompanion_same_original_sentences
    [Finite A] [Nonempty A] [Finite σ.Op] [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : X ⊨ actualNativeNonemptyCompanionTheory σ A)
    (hY : Y ⊨ actualNativeNonemptyCompanionTheory σ A) :
    ∀ φ : σ.actualFirstOrderLanguage.Sentence, X ⊨ φ ↔ Y ⊨ φ := by
  have hx := ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A := A)).mp hX).1
  have hy := ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A := A)).mp hY).1
  obtain ⟨K, aK, hK, f, g, hf, hg⟩ := actualResidual_jointly_embeds hx hy
  let _ : AlgebraOf σ K := aK
  obtain ⟨M, aM, hM, j, hj⟩ := actual_native_companion_cofinal hK
  let _ : AlgebraOf σ M := aM
  obtain ⟨eX, _⟩ := actual_native_companion_model_complete hX hM (BooleanPower.compose j f) (hj.comp hf)
  obtain ⟨eY, _⟩ := actual_native_companion_model_complete hY hM (BooleanPower.compose j g) (hj.comp hg)
  intro φ
  exact (eX.map_sentence φ).trans (eY.map_sentence φ).symm

variable [Finite A] [Nonempty A] [Finite σ.Op]

local notation "𝕃" => σ.actualFirstOrderLanguage
local notation "𝕋" => actualNativeNonemptyCompanionTheory σ A

theorem actual_bundled_companion_models_elementarily_equivalent
    (X Y : Language.Theory.ModelType.{v,0,u} 𝕋) : X ≅[𝕃] Y := by
  let s : σ.actualFirstOrderLanguage.Structure X := X.struc
  let t : σ.actualFirstOrderLanguage.Structure Y := Y.struc
  let _ : AlgebraOf σ X := actualAlgebraOfFirstOrderStructure s
  let _ : AlgebraOf σ Y := actualAlgebraOfFirstOrderStructure t
  have hx := (actualNativeTheory_model_roundtrip s 𝕋).2 X.is_model
  have hy := (actualNativeTheory_model_roundtrip t 𝕋).2 Y.is_model
  exact Language.elementarilyEquivalent_iff.2 (fun φ =>
    (actualNativeSentence_realize_roundtrip s φ).symm.trans
      ((actualNativeCompanion_same_original_sentences hx hy φ).trans
        (actualNativeSentence_realize_roundtrip t φ)))

/-- Complete theory of one actual model can be realized in the base
universe without altering the language or replacing the source model.
This supplies the universe compatibility required by stock IsComplete. -/
private theorem actual_companion_model_small_sentence_clone
    (P : Type w) [σ.actualFirstOrderLanguage.Structure P] [Nonempty P] (hP : P ⊨ 𝕋) :
    ∃ Q : Language.Theory.ModelType.{v,0,u} 𝕋, P ≅[𝕃] Q := by
  let D := σ.actualFirstOrderLanguage.completeTheory P
  let _ : P ⊨ D := ⟨fun _ h => h⟩
  let _ : Small.{u} σ.Op := Countable.toSmall _
  let _ : Small.{u} σ.actualFirstOrderLanguage.Symbols := small_map (MixedProfiles.actualOperationLanguageSymbolsEquiv σ)
  have hS : Nonempty (Language.Theory.ModelType.{v,0,u} D) :=
    actual_satisfiable_has_model_in_small_symbol_universe (Language.Theory.Model.isSatisfiable P)
  obtain ⟨Q⟩ := hS
  let Q' := Q.subtheoryModel (show 𝕋 ⊆ D from fun φ hφ => hP.realize_of_mem φ hφ)
  refine ⟨Q',Language.elementarilyEquivalent_iff.2 (fun φ => ?_)⟩
  refine ⟨fun h => Q.is_model.realize_of_mem φ h,fun h => ?_⟩
  by_contra hn
  exact (Language.Sentence.realize_not Q).1
    (Q.is_model.realize_of_mem φ.not ((Language.Sentence.realize_not P).2 hn)) h

/-- The stock semantic completeness predicate for the original
single-generator native theory, not only coherence of one universe's
particular standardized representatives. -/
theorem actual_native_companion_isComplete : (actualNativeNonemptyCompanionTheory σ A).IsComplete := by
  refine Language.Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨?_,?_⟩
  · obtain ⟨Z,aZ,hZ,_,_⟩ := actual_native_companion_cofinal
      (MixedProfiles.residual_self (σ := σ) (G := A))
    let _ : AlgebraOf σ Z := aZ
    let _ : Z ⊨ 𝕋 := hZ
    let _ : Nonempty Z := ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A := A)).1 hZ).2.2
    exact Language.Theory.Model.isSatisfiable Z
  · intro M N
    obtain ⟨M',hM⟩ := actual_companion_model_small_sentence_clone M M.is_model
    obtain ⟨N',hN⟩ := actual_companion_model_small_sentence_clone N N.is_model
    exact hM.trans ((actual_bundled_companion_models_elementarily_equivalent M' N').trans hN.symm)

end
end InvariantsUniversality.ResidualDetector.ActualCompanionCompleteness

#print axioms InvariantsUniversality.ResidualDetector.ActualCompanionCompleteness.actual_native_companion_isComplete
