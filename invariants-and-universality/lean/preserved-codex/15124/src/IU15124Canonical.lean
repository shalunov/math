import IU15124Atomic
import IU15124AffinePP
import IUPrinted15121ActualNativeCompanionBothBoundElementaryHostComparison
import IUPrinted15121ActualOriginalNativeCompanionSemanticCompleteness

/-! Scope of the two complete theories in §15.12.4. No identification of
the theories is used. Models are stock structures in the original signature. -/
open FirstOrder
open scoped Cardinal
namespace InvariantsUniversality.ResidualDetector.AtomicTest
universe u v
noncomputable section

variable {σ : Signature.{v}} {A B : Type u} [AlgebraOf σ A] [Finite A]
  [BooleanAlgebra B] [Nontrivial B]
  {T : σ.actualFirstOrderLanguage.Theory}

/-- The two choices in the printed corollary. -/
def Canonical (σ : Signature.{v}) (A B : Type u) [AlgebraOf σ A] [Finite A]
    [BooleanAlgebra B] (T : σ.actualFirstOrderLanguage.Theory) : Prop :=
  T = actualNativeNonemptyCompanionTheory σ A ∨ T = actualAtomlessPowerTheory σ B A

variable [Nonempty A]

omit [Nontrivial B] in
theorem canonical_nonempty (ht : Canonical σ A B T)
    {D : Type*} [σ.actualFirstOrderLanguage.Structure D] (hD : D ⊨ T) : Nonempty D := by
  apply (Language.model_nonemptyTheory_iff σ.actualFirstOrderLanguage).mp
  rcases ht with rfl | rfl
  · exact (Language.Theory.model_union_iff.mp hD).2
  · have hN : BooleanPower B A ⊨ σ.actualFirstOrderLanguage.nonemptyTheory :=
      (Language.model_nonemptyTheory_iff _).mpr
        ⟨LocallyConstant.const (StonePoint B) (Classical.choice ‹Nonempty A›)⟩
    exact Language.Theory.model_iff_subset_completeTheory.mpr
      ((Language.Theory.model_iff_subset_completeTheory.mp hN).trans
        (Language.Theory.model_iff_subset_completeTheory.mp hD))

/-- Use precisely the original elementary enlargement for the power theory.
The residual conclusion for the companion is its existing axiomatization. -/
theorem canonical_residual (hB : ∀ b : B, ¬ IsAtom b) (ht : Canonical σ A B T)
    {D : Type u} [AlgebraOf σ D] (hD : D ⊨ T) : IsResidualOf σ A D := by
  rcases ht with rfl | rfl
  · exact (actualNativeNonemptyCompanion_models_iff_residual_primitive.mp hD).1
  · obtain ⟨C,_,_,_,⟨e⟩⟩ := actual_atomless_power_model_small_elementary_enlargement
      (σ:=σ) (A:=A) hB hD (max (#D) Cardinal.aleph0) (le_max_right _ _) (le_max_left _ _)
    exact MixedProfiles.residual_restrict (MixedProfiles.elementaryToOriginalHom e)
      e.injective booleanPower_isResidual

/-- Uniform finite OP bounds for all original formulas, independently of
the choice of model, coefficients and origin. -/
theorem abelian_stable {E : Set (Equation σ)} (hA : ModelsEquations E A)
    (hE : EquationsCongruenceModular E A) (hB : ∀ b : B, ¬ IsAtom b)
    (ht : Canonical σ A B T) (ha : Abelian σ A) : Stable.{u,v} T := by
  intro X Y _ _ φ
  obtain ⟨n,hn,h⟩ := affine_no_order.{u,v} φ
  refine ⟨n,hn,?_⟩
  intro D s hD x y hxy
  let _ : Nonempty D := canonical_nonempty ht hD
  let _ : AlgebraOf σ D := actualAlgebraOfFirstOrderStructure s
  have hd := (actualNativeTheory_model_roundtrip s T).mpr hD
  have hr := canonical_residual hB ht hd
  obtain ⟨G,hf,hop⟩ := affine_model hA hE (abelian_iff.mp ha) hr
  let _ : AddCommGroup D := G
  apply h D hf hop x y
  intro i j
  exact (actualNativeBoundedFormula_realize_roundtrip s φ (Sum.elim (x i) (y j))
    (default : Fin 0 → D)).trans (hxy i j)

variable [Finite σ.Op]

omit [Nontrivial B] in
theorem canonical_complete (ht : Canonical σ A B T) : T.IsComplete := by
  rcases ht with rfl | rfl
  · exact ActualCompanionCompleteness.actual_native_companion_isComplete
  · let _ : Nonempty (BooleanPower B A) :=
      ⟨LocallyConstant.const (StonePoint B) (Classical.choice ‹Nonempty A›)⟩
    exact Language.completeTheory.isComplete _ _

theorem nonabelian_ip (hB : ∀ b : B, ¬ IsAtom b) (ht : Canonical σ A B T)
    (ha : ¬ Abelian σ A) : IP.{u,v} T := by
  obtain ⟨k,l,t,_,_,_,_,_,_,_,_,h₁,h₂⟩ := common_atomic_ip hB ha
  refine ⟨Fin k, Fin l ⊕ Fin l, inferInstance, inferInstance, equation t, ?_⟩
  rcases ht with rfl | rfl
  · exact h₁
  · exact h₂

theorem branch_equivalences {E : Set (Equation σ)} (hA : ModelsEquations E A)
    (hE : EquationsCongruenceModular E A) (hB : ∀ b : B, ¬ IsAtom b)
    (ht : Canonical σ A B T) :
    (Abelian σ A ↔ Stable.{u,v} T) ∧ (Stable.{u,v} T ↔ NIP.{u,v} T) ∧
    (Abelian σ A ↔ NIP.{u,v} T) ∧ (¬ Abelian σ A ↔ IP.{u,v} T) := by
  have hs := abelian_stable hA hE hB ht
  have hi := nonabelian_ip hB ht
  have hn : NIP.{u,v} T → Abelian σ A :=
    fun h => Classical.byContradiction fun hna => h (hi hna)
  exact ⟨⟨hs, fun h => hn (stable_nip h)⟩,⟨stable_nip,fun h => hs (hn h)⟩,
    ⟨fun h => stable_nip (hs h),hn⟩,⟨hi,fun h ha => stable_nip (hs ha) h⟩⟩

#print axioms canonical_nonempty
#print axioms canonical_residual
#print axioms abelian_stable
#print axioms canonical_complete
#print axioms nonabelian_ip
#print axioms branch_equivalences
end
end InvariantsUniversality.ResidualDetector.AtomicTest
