import IUPrinted15123ActualMixedExistentialClosureIsDisjointMaximalComponents

/-! The original finite diagram distinguishes actual maximal component
models even by a single existential sentence. Thus elementary equivalence
cannot identify distinct existing maximal components. -/

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)] [Finite σ.Op]

theorem distinct_maximal_ec_components_separated_by_actual_existential_diagram
    {p q : MaximalProfileClasses (σ:=σ) A} (hne : p ≠ q)
    {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) X)
    (hY : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) Y) :
    ∃ φ : σ.actualFirstOrderLanguage.Sentence, φ.IsExistential ∧
      FirstOrder.Language.Sentence.Realize X φ ∧ ¬ FirstOrder.Language.Sentence.Realize Y φ := by
  let P := MaximalProfileBase (σ:=σ) A p
  obtain ⟨n,⟨enum⟩⟩ := Finite.exists_equiv_fin P
  obtain ⟨c,hc⟩ := profile_ec_contains_coefficients P X hX
  refine ⟨profileDiagramSentence P enum,profileDiagramSentence_isExistential P enum,
    (profileDiagramSentence_iff_embedding P enum X).mpr ⟨c,hc⟩,?_⟩
  intro contradiction
  obtain ⟨g,hg⟩ := (profileDiagramSentence_iff_embedding P enum Y).mp contradiction
  have hP := maximal_profile_persists A p (residual_maximal_is_mixed A q hY.1) g hg
  let idHom : Hom σ Y Y := {toFun := id, preserves := fun _ _ => rfl}
  exact hne (no_embedding_between_distinct_maximal_components A hY hP idHom (fun _ _ h => h)).symm

theorem distinct_maximal_ec_components_not_elementarilyEquivalent
    {p q : MaximalProfileClasses (σ:=σ) A} (hne : p ≠ q)
    {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) X)
    (hY : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) Y) :
    ¬ FirstOrder.Language.ElementarilyEquivalent σ.actualFirstOrderLanguage X Y := by
  intro equiv
  obtain ⟨φ,_,hx,hy⟩ := distinct_maximal_ec_components_separated_by_actual_existential_diagram
    A hne hX hY
  exact hy ((FirstOrder.Language.elementarilyEquivalent_iff.mp equiv φ).mp hx)

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
