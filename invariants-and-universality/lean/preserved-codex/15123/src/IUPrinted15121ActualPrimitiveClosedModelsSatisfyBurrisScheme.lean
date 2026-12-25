import IUPrinted15121ActualGraphBlockersAreLiteralPrimitiveFormulas

open FirstOrder

namespace InvariantsUniversality.ResidualDetector.ActualCompanion

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G] [Finite A] [Nonempty A]

theorem graph_blocker_reflects_in_actual_primitive_closed
    (hG : ActualPrimitiveClosed σ A G)
    {n : ℕ} (k : ActualPrimitiveMatrix.GraphBlocker.{u,v} σ n) (a : Fin n → G)
    {H : Type u} [AlgebraOf σ H] (hH : IsResidualOf σ A H) (f : Hom σ G H)
    (hf : Function.Injective f.toFun)
    (h : k.originalExistentialFormula.Realize (f.toFun ∘ a)) :
    k.originalExistentialFormula.Realize a := by
  obtain ⟨m,φ,hφ⟩ := k.exists_actual_primitive_formula
  obtain ⟨b,hb⟩ := (φ.originalPrimitiveFormula_realize_iff (f.toFun ∘ a)).1
    ((hφ H _).2 h)
  have hExt : φ.CanRealizeInResidualExtension (A := A) a := ⟨H,inferInstance,hH,f,b,hf,hb⟩
  exact (hφ G a).1 ((φ.originalPrimitiveFormula_realize_iff a).2 (hG φ a hExt))

/-- Exact converse for the actual source-only Burris axiom scheme:
a genuine primitive-closed residual algebra satisfies every selected
finite disjunction. The representative moves into one atomless
power, and then the original existence property reflects it back. -/
theorem actual_primitive_closed_models_scheme (hR : IsResidualOf σ A G)
    (hG : ActualPrimitiveClosed σ A G) : G ⊨ theory σ A := by
  classical
  rw [FirstOrder.Language.Theory.model_iff]
  intro τ hτ
  rcases hτ with hr | ⟨n,m,φ,rfl⟩
  · exact (residual_models_actual_horn hR).realize_of_mem τ hr
  · apply (realize_axiom_iff (A := A) (G := G) φ).2
    intro a
    by_cases ha : φ.CanRealizeInResidualExtension (A := A) a
    · exact Or.inl ((φ.originalPrimitiveFormula_realize_iff a).2 (hG φ a ha))
    · obtain ⟨k,hk,hblock⟩ := φ.actual_original_language_primitive_blocker a ha
      have hkP : k.originalExistentialFormula ∈ blockerFragment σ A n := ⟨k,rfl⟩
      obtain ⟨ψ,hψ,hEq⟩ := chooseActualBlockerRepresentative (A := A) hkP
      have hψBlock : disjointOnActualAtomlessPowers (A := A) φ.originalPrimitiveFormula ψ := by
        intro D _ _ hD x hψx
        exact hblock (BooleanPower D A) booleanPower_isResidual x ((hEq D hD x).2 hψx)
      obtain ⟨l,hl⟩ := blockerRepresentatives_subset (A := A) n hψ
      obtain ⟨C,hAt,j,hj⟩ := actual_residual_embeds_in_atomless_power hR
      have hkC : k.originalExistentialFormula.Realize (j.toFun ∘ a) :=
        k.originalExistentialFormula_preserved_by_hom j hj a hk
      have hψC : ψ.Realize (j.toFun ∘ a) := (hEq C.Carrier hAt _).1 hkC
      have hlG : l.originalExistentialFormula.Realize a :=
        graph_blocker_reflects_in_actual_primitive_closed hG l a booleanPower_isResidual j hj (hl.symm ▸ hψC)
      exact Or.inr ⟨⟨ψ,hψ,hψBlock⟩,hl ▸ hlG⟩

theorem actual_scheme_models_iff_residual_primitive_closed :
    G ⊨ theory σ A ↔ IsResidualOf σ A G ∧ ActualPrimitiveClosed σ A G := by
  constructor
  · intro h
    have hH : G ⊨ actualResidualHornTheory σ A :=
      FirstOrder.Language.Theory.Model.mono h Set.subset_union_left
    have hr := models_actual_horn_implies_residual hH
    exact ⟨hr,model_of_actual_scheme_is_primitive_closed hr h⟩
  · rintro ⟨hr,hc⟩
    exact actual_primitive_closed_models_scheme hr hc

end
end InvariantsUniversality.ResidualDetector.ActualCompanion

#print axioms InvariantsUniversality.ResidualDetector.ActualCompanion.actual_scheme_models_iff_residual_primitive_closed
