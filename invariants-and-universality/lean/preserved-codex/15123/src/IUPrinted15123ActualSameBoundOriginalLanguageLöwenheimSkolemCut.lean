import IUPrinted15123ActualFiniteExistentialProfileDiagram
import Mathlib.ModelTheory.Skolem

/-! The original finite operation language and exact same-bound downward
Löwenheim–Skolem cut. The endpoint preserves the actual original
embedding, and does not construct an unrestricted companion model. -/

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable (σ : Signature.{v})

/-- Count original operation symbols once, including each constant at
arity zero, and do not add any relations. -/
def actualOperationLanguageSymbolsEquiv : σ.actualFirstOrderLanguage.Symbols ≃ σ.Op where
  toFun
    | .inl ⟨_,o⟩ => o.val
    | .inr ⟨_,r⟩ => Empty.elim r
  invFun o := .inl ⟨σ.arity o,⟨o,rfl⟩⟩
  left_inv := by
    rintro (⟨n,⟨o,h⟩⟩ | ⟨_,r⟩)
    · cases h
      rfl
    · exact Empty.elim r
  right_inv _ := rfl

theorem actualOperationLanguage_card_lt_aleph0 [Finite σ.Op] :
    σ.actualFirstOrderLanguage.card < Cardinal.aleph0 := by
  let _ : Finite σ.actualFirstOrderLanguage.Symbols :=
    Finite.of_injective _ (actualOperationLanguageSymbolsEquiv σ).injective
  exact Cardinal.lt_aleph0_of_finite _

variable {σ}
variable {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

/-- Keep the image of the identical given original homomorphism in an
elementary substructure of the same upper cardinal bound. Works for any
actual source theory (T), without a countability restriction on the model. -/
theorem actual_original_embedding_same_bound_elementary_cut [Finite σ.Op]
    (T : σ.actualFirstOrderLanguage.Theory)
    (hY : FirstOrder.Language.Theory.Model Y T)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (τ : Cardinal.{u}) (hτ : Cardinal.aleph0 ≤ τ) (hX : #X ≤ τ) :
    ∃ S : σ.actualFirstOrderLanguage.ElementarySubstructure Y, #S ≤ τ ∧
      FirstOrder.Language.Theory.Model S T ∧
      ∃ e : σ.actualFirstOrderLanguage.Embedding X S, ∀ x, (e x : Y) = f.toFun x := by
  classical
  let L := σ.actualFirstOrderLanguage
  have hs : #(Set.range f.toFun) ≤ τ := Cardinal.mk_range_le.trans hX
  have hl : Cardinal.lift.{u} L.card ≤ Cardinal.lift.{v} τ :=
    (Cardinal.lift_lt_aleph0.mpr (actualOperationLanguage_card_lt_aleph0 σ)).le.trans
      (Cardinal.aleph0_le_lift.mpr hτ)
  have hCore : ∃ S : L.ElementarySubstructure Y, #S ≤ τ ∧ Set.range f.toFun ⊆ (S : Set Y) := by
    by_cases h : #Y ≤ τ
    · let S : L.ElementarySubstructure Y := ⊤
      refine ⟨S,(Cardinal.mk_le_of_injective S.subtype_injective).trans h,?_⟩
      intro y _
      exact FirstOrder.Language.ElementarySubstructure.mem_top y
    · have hbig : τ ≤ #Y := (lt_of_not_ge h).le
      obtain ⟨S,hContains,hEq⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq
        L (Set.range f.toFun) τ hτ (Cardinal.lift_le.mpr hs) hl (Cardinal.lift_le.mpr hbig)
      exact ⟨S,(Cardinal.lift_inj.mp hEq).le,hContains⟩
  obtain ⟨S,hS,hContains⟩ := hCore
  let a := asProfileLanguageEmbedding f hf
  have ha (x : X) : a x ∈ S.toSubstructure := hContains (Set.mem_range_self x)
  refine ⟨S,hS,(S.theory_model_iff T).mpr hY,a.codRestrict S.toSubstructure ha,?_⟩
  intro x
  rfl

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
