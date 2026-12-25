import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Logic.Small.List
import Mathlib.Basic.Countable.Small
import Mathlib.Logic.Equiv.Sum

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

/-- The original finite signature and actual G names are small in G's
universe, even if the signature was stated in a separate universe. -/
theorem actualFiniteSignature_symbolsWithNames_small
    (σ : Signature.{v}) [Finite σ.Op] (G : Type u) :
    Small.{u} (σ.actualFirstOrderLanguage[[G]]).Symbols := by
  let L := σ.actualFirstOrderLanguage
  let C := Language.constantsOn G
  let e : (Σ n, L.Functions n) ≃ σ.Op :=
    { toFun := fun x => x.2.val
      invFun := fun o => ⟨σ.arity o,⟨o,rfl⟩⟩
      left_inv := by rintro ⟨n,o,ho⟩; cases ho; rfl
      right_inv := fun _ => rfl }
  let _ : Small.{u} σ.Op := Countable.toSmall _
  let _ : Small.{u} (Σ n, L.Functions n) := small_map e
  let _ : ∀ n : ℕ, Small.{u} (C.Functions n) := fun n => by
    cases n with
    | zero => exact inferInstanceAs (Small.{u} G)
    | succ n => exact small_subsingleton _
  let _ : Small.{u} (Σ n, C.Functions n) := inferInstance
  let _ : Small.{u} (Σ n, (L.sum C).Functions n) :=
    small_map (Equiv.sigmaSumDistrib L.Functions C.Functions)
  let _ : IsEmpty (Σ n, (L.sum C).Relations n) := ⟨fun x => by
    rcases x with ⟨n,h | h⟩ <;> exact Empty.elim h⟩
  exact inferInstanceAs (Small.{u} ((Σ n, (L.sum C).Functions n) ⊕ (Σ n, (L.sum C).Relations n)))

/-- Genuine compactness models with a small collection of symbols can
be interpreted on a carrier in that same universe. The expanded
constants remain named, because the Skolem cut is in the expanded language. -/
theorem actual_satisfiable_has_model_in_small_symbol_universe
    {L : Language.{v,w}} [Small.{u} L.Symbols] {T : L.Theory}
    (h : T.IsSatisfiable) : Nonempty (Language.Theory.ModelType.{v,w,u} T) := by
  obtain ⟨M⟩ := h
  let _ : Small.{u} (Σ n, L.Functions n) :=
    small_of_injective (f := (Sum.inl : (Σ n, L.Functions n) → L.Symbols)) Sum.inl_injective
  let _ : Small.{u} (Σ n, L.Relations n) :=
    small_of_injective (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective
  let _ : ∀ n : ℕ, Small.{u} (L.Term (Empty ⊕ Fin n)) := fun _ =>
    small_of_injective Language.Term.listEncode_injective
  let _ : Small.{u} (Σ n, L.BoundedFormula Empty n) :=
    small_of_injective Language.BoundedFormula.listEncode_sigma_injective
  let sk : (Σ n, L.skolem₁.Functions n) → (Σ n, L.BoundedFormula Empty n) :=
    Sigma.map Nat.succ (fun _ => id)
  let _ : Small.{u} (Σ n, L.skolem₁.Functions n) :=
    small_of_injective (f := sk) (Nat.succ_injective.sigma_map (fun _ => Function.injective_id))
  let LS := L.sum L.skolem₁
  let _ : Small.{u} (Σ n, LS.Functions n) :=
    small_map (Equiv.sigmaSumDistrib L.Functions L.skolem₁.Functions)
  let S₀ : LS.Substructure M := ⊥
  let S := S₀.elementarySkolem₁Reduct
  let _ : Small.{u} (∅ : Set M) := small_subsingleton _
  let _ : Small.{u} (LS.Term (∅ : Set M)) :=
    small_of_injective Language.Term.listEncode_injective
  let _ : Small.{u} S := by
    change Small.{u} S₀
    change Small.{u} (⊥ : LS.Substructure M)
    rw [← Language.Substructure.closure_empty, ← SetLike.coe_sort_coe,
      Language.Substructure.coe_closure_eq_range_term_realize]
    exact small_range _
  exact ⟨(S.toModel T).shrink⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actualFiniteSignature_symbolsWithNames_small
#print axioms InvariantsUniversality.ResidualDetector.actual_satisfiable_has_model_in_small_symbol_universe
