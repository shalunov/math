import IUPrinted15121ActualResidualCofinalBurrisSchemeByIncreasingNativeChain
import IUPrinted15121ActualRobinsonModelCompletenessFromPrimitiveReflection
import IUPrinted15121ActualPrimitiveIsGenuineStockExistential
import IUPrinted15123ActualMixedExistentialClosureIsDisjointMaximalComponents

/-! The actual single-generator Burris model companion at the original
language, with the standard nonempty model convention made explicit.
This combines the real increasing native chain with the fully original
Robinson diagram factor; it does not assume model completeness. -/

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A X Y : Type u}
variable [AlgebraOf σ A] [AlgebraOf σ X] [AlgebraOf σ Y] [Finite A] [Nonempty A]

def actualNativeNonemptyCompanionTheory (σ : Signature.{v}) (A : Type u)
    [AlgebraOf σ A] [Finite A] : σ.actualFirstOrderLanguage.Theory :=
  ActualCompanion.theory σ A ∪ σ.actualFirstOrderLanguage.nonemptyTheory

theorem actualNativeNonemptyCompanion_models_iff_residual_primitive :
    X ⊨ actualNativeNonemptyCompanionTheory σ A ↔
      IsResidualOf σ A X ∧ ActualPrimitiveClosed σ A X ∧ Nonempty X := by
  rw [actualNativeNonemptyCompanionTheory,FirstOrder.Language.Theory.model_union_iff,
    ActualCompanion.actual_scheme_models_iff_residual_primitive_closed,
    FirstOrder.Language.model_nonemptyTheory_iff,and_assoc]

theorem actual_native_companion_model_complete [Finite σ.Op]
    (hX : X ⊨ actualNativeNonemptyCompanionTheory σ A)
    (hY : Y ⊨ actualNativeNonemptyCompanionTheory σ A)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    ∃ e : σ.actualFirstOrderLanguage.ElementaryEmbedding X Y,∀ x,e x = f.toFun x := by
  refine actual_original_model_complete_of_primitive_reflection
    (actualNativeNonemptyCompanionTheory σ A) ?_ ?_ hX hY f hf
  · intro D _ hD
    exact ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A) (X:=D)).mp hD).2.2
  · intro D E _ _ hD hE g hg n m φ a h
    have hD := (actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A) (X:=D)).mp hD
    have hE := (actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A) (X:=E)).mp hE
    obtain ⟨b,hb⟩ := (φ.originalPrimitiveFormula_realize_iff (g.toFun ∘ a)).mp h
    exact (φ.originalPrimitiveFormula_realize_iff a).mpr
      (hD.2.1 φ a ⟨E,inferInstance,hE.1,g,b,hg,hb⟩)

/-- Every original residual algebra embeds into a genuine companion
model. Empty residual subalgebras (if present in a constant-free
signature) pose no exception: first embed into the actual base. -/
theorem actual_native_companion_cofinal [Finite σ.Op]
    (hX : IsResidualOf σ A X) :
    ∃ (Y : Type u) (aY : AlgebraOf σ Y),
      @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage Y
          (@actualFirstOrderStructure σ Y aY) (actualNativeNonemptyCompanionTheory σ A) ∧
        ∃ f : @Hom σ X Y _ aY, Function.Injective f.toFun := by
  classical
  by_cases h : Nonempty X
  · let _ : Nonempty X := h
    obtain ⟨Y,aY,_,hY,f,hf⟩ := actual_companion_cofinal_hom hX
    let _ : AlgebraOf σ Y := aY
    have hNe : Nonempty Y := Nonempty.map f.toFun h
    have hN : Y ⊨ σ.actualFirstOrderLanguage.nonemptyTheory :=
      (FirstOrder.Language.model_nonemptyTheory_iff _).mpr hNe
    exact ⟨Y,aY,hY.union hN,f,hf⟩
  · let z : Hom σ X A :=
      { toFun x := (h ⟨x⟩).elim
        preserves o a := (h ⟨AlgebraOf.eval (σ:=σ) o a⟩).elim }
    have hz : Function.Injective z.toFun := fun a _ _ => (h ⟨a⟩).elim
    obtain ⟨Y,aY,_,hY,f,hf⟩ :=
      actual_companion_cofinal_hom (MixedProfiles.residual_self (σ:=σ) (G:=A))
    let _ : AlgebraOf σ Y := aY
    have hNe : Nonempty Y := Nonempty.map f.toFun inferInstance
    have hN : Y ⊨ σ.actualFirstOrderLanguage.nonemptyTheory :=
      (FirstOrder.Language.model_nonemptyTheory_iff _).mpr hNe
    exact ⟨Y,aY,hY.union hN,BooleanPower.compose f z,hf.comp hz⟩

theorem actual_native_companion_models_iff_ec [Finite σ.Op] :
    X ⊨ actualNativeNonemptyCompanionTheory σ A ↔
      MixedProfiles.ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ A D) X := by
  constructor
  · intro hX
    have hR := ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A)).mp hX).1
    refine ⟨hR,?_⟩
    intro D _ hD f hf α φ hφ a h
    obtain ⟨E,aE,hE,g,hg⟩ := actual_native_companion_cofinal hD
    let _ : AlgebraOf σ E := aE
    obtain ⟨e,he⟩ := actual_native_companion_model_complete hX hE
      (BooleanPower.compose g f) (hg.comp hf)
    let q := MixedProfiles.asProfileLanguageEmbedding g hg
    have hRead := hφ.realize_embedding q (v:=f.toFun ∘ a) (xs:=(default : Fin 0→D)) h
    have hZero : q ∘ (default : Fin 0→D) = (default : Fin 0→E) := funext fun i => Fin.elim0 i
    rw [hZero] at hRead
    apply (e.map_formula φ a).mp
    have hA : e ∘ a = q ∘ (f.toFun ∘ a) := funext fun i => he (a i)
    rw [hA]
    exact hRead
  · intro hX
    apply (actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A)).mpr
    have hNe : Nonempty X := by
      obtain ⟨c,_⟩ := MixedProfiles.profile_ec_contains_coefficients A X hX
      exact Nonempty.map c.toFun inferInstance
    refine ⟨hX.1,?_,hNe⟩
    intro n m d a hD
    obtain ⟨D,sD,hD,f,b,hf,hb⟩ := hD
    let _ : AlgebraOf σ D := sD
    have h := hX.2 D hD f hf d.originalPrimitiveFormula
      (ActualPrimitiveMatrix.actualPrimitive_originalFormula_isExistential d) a
      ((d.originalPrimitiveFormula_realize_iff (f.toFun ∘ a)).mpr ⟨b,hb⟩)
    exact (d.originalPrimitiveFormula_realize_iff a).mp h

end
end InvariantsUniversality.ResidualDetector
