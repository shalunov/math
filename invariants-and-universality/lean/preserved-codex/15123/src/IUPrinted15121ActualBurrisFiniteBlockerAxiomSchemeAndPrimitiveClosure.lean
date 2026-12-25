import IUPrinted15121ActualAtomlessPowerSameBoundCofinalityAndCompleteTheory
import IUPrinted15121ActualPrimitiveAndExistentialBlockerFormulasInOriginalLanguage

open Set FirstOrder
open FirstOrder.Language (Formula)

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G] [Finite A]

def ActualPrimitiveClosed (σ : Signature.{v}) (A G : Type u)
    [AlgebraOf σ A] [AlgebraOf σ G] : Prop :=
  ∀ {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m) (a : Fin n → G),
    φ.CanRealizeInResidualExtension (A := A) a → ∃ b : Fin m → G, φ.realizesAt a b

namespace ActualCompanion

def blockerFragment (σ : Signature.{v}) (_carrier : Type u) (n : ℕ) : Set (σ.actualFirstOrderLanguage.Formula (Fin n)) :=
  Set.range (ActualPrimitiveMatrix.GraphBlocker.originalExistentialFormula
    (σ := σ) (n := n) : ActualPrimitiveMatrix.GraphBlocker.{u,v} σ n → _)

def blockerRepresentatives (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] [Finite A] (n : ℕ) :
    Set (σ.actualFirstOrderLanguage.Formula (Fin n)) :=
  Classical.choose (actual_finite_representatives_modulo_atomless_powers (A := A) (blockerFragment σ A n))

theorem blockerRepresentatives_finite (n : ℕ) :
    (blockerRepresentatives σ A n).Finite :=
  (Classical.choose_spec (actual_finite_representatives_modulo_atomless_powers
    (A := A) (blockerFragment σ A n))).1

theorem blockerRepresentatives_subset (n : ℕ) :
    blockerRepresentatives σ A n ⊆ blockerFragment σ A n :=
  (Classical.choose_spec (actual_finite_representatives_modulo_atomless_powers
    (A := A) (blockerFragment σ A n))).2.1

theorem chooseActualBlockerRepresentative {n : ℕ} {φ : σ.actualFirstOrderLanguage.Formula (Fin n)}
    (h : φ ∈ blockerFragment σ A n) :
    ∃ ψ ∈ blockerRepresentatives σ A n, ∀ (D : Type u) [BooleanAlgebra D] [Nontrivial D],
      (∀ a : D, ¬ IsAtom a) → ∀ v : Fin n → BooleanPower D A, φ.Realize v ↔ ψ.Realize v :=
  (Classical.choose_spec (actual_finite_representatives_modulo_atomless_powers
    (A := A) (blockerFragment σ A n))).2.2 φ h

def disjointOnActualAtomlessPowers {n : ℕ} (φ ψ : σ.actualFirstOrderLanguage.Formula (Fin n)) : Prop :=
  ∀ (D : Type u) [BooleanAlgebra D] [Nontrivial D], (∀ a : D, ¬ IsAtom a) →
    ∀ x : Fin n → BooleanPower D A, ψ.Realize x → ¬ φ.Realize x

def incompatibleRepresentatives {n : ℕ} (φ : σ.actualFirstOrderLanguage.Formula (Fin n)) :=
  {ψ : σ.actualFirstOrderLanguage.Formula (Fin n) //
    ψ ∈ blockerRepresentatives σ A n ∧ disjointOnActualAtomlessPowers (A := A) φ ψ}

instance finiteIncompatibleRepresentatives {n : ℕ} (φ : σ.actualFirstOrderLanguage.Formula (Fin n)) :
    Finite (incompatibleRepresentatives (A := A) φ) :=
  ((blockerRepresentatives_finite (σ := σ) (A := A) n).subset fun _ h => h.1).to_subtype

/-- The finite disjunction of actual original-language existential
blocker representatives, not a definability premise. -/
def blockerFormula {n : ℕ} (φ : σ.actualFirstOrderLanguage.Formula (Fin n)) :
    σ.actualFirstOrderLanguage.Formula (Fin n) :=
  Formula.iSup (fun ψ : incompatibleRepresentatives (A := A) φ => ψ.val)

def axiomSentence {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m) : σ.actualFirstOrderLanguage.Sentence :=
  Formula.iAlls (Fin n) ((φ.originalPrimitiveFormula ⊔
    blockerFormula (A := A) φ.originalPrimitiveFormula).relabel Sum.inr)

/-- Burris's primitive-witness axiom scheme for the original language
and a single generator. Establishing cofinal models of this theory
is a separate conclusion, not a field of its definition. -/
def theory (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] [Finite A] :
    σ.actualFirstOrderLanguage.Theory :=
  actualResidualHornTheory σ A ∪ {τ | ∃ (n m : ℕ) (φ : ActualPrimitiveMatrix σ n m),
    τ = axiomSentence (A := A) φ}

theorem realize_axiom_iff {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m) :
    G ⊨ axiomSentence (A := A) φ ↔ ∀ x : Fin n → G,
      φ.originalPrimitiveFormula.Realize x ∨
        ∃ ψ : incompatibleRepresentatives (A := A) φ.originalPrimitiveFormula, ψ.val.Realize x := by
  change Formula.Realize (axiomSentence (A := A) φ) (default : Empty → G) ↔ _
  rw [axiomSentence,Formula.realize_iAlls]
  refine forall_congr' (fun x => ?_)
  rw [Formula.realize_relabel]
  change (φ.originalPrimitiveFormula ⊔ blockerFormula (A := A) φ.originalPrimitiveFormula).Realize x ↔ _
  simp only [Formula.realize_sup,blockerFormula,Formula.realize_iSup]

/-- Every residual model of the actual axiom scheme already realizes
every permitted primitive extension, using no model-completeness or
companion existence as an assumption. -/
theorem model_of_actual_scheme_is_primitive_closed (hG : IsResidualOf σ A G)
    (h : G ⊨ theory σ A) : ActualPrimitiveClosed σ A G := by
  classical
  intro n m φ a ha
  have hr := (realize_axiom_iff (A := A) (G := G) φ).1
    (h.realize_of_mem (axiomSentence (A := A) φ) (Or.inr ⟨n,m,φ,rfl⟩)) a
  rcases hr with hTrue | ⟨ψ,hψ⟩
  · exact (φ.originalPrimitiveFormula_realize_iff a).1 hTrue
  · obtain ⟨k,hk⟩ := blockerRepresentatives_subset (A := A) n ψ.property.1
    obtain ⟨H,hi,hH,j,b,hj,hb⟩ := ha
    let _ : AlgebraOf σ H := hi
    obtain ⟨D,hDa,r,hr⟩ := actual_residual_embeds_in_atomless_power hH
    let f := BooleanPower.compose r j
    have hf : Function.Injective f.toFun := hr.comp hj
    let x := f.toFun ∘ a
    have hp : φ.originalPrimitiveFormula.Realize x :=
      φ.actualPrimitiveFormula_preserved_by_hom r hr (j.toFun ∘ a)
        ((φ.originalPrimitiveFormula_realize_iff (j.toFun ∘ a)).2 ⟨b,hb⟩)
    have hψ' : ψ.val.Realize x := hk ▸ k.originalExistentialFormula_preserved_by_hom f hf a (hk.symm ▸ hψ)
    exact (ψ.property.2 D.Carrier hDa x hψ' hp).elim

end ActualCompanion
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualCompanion.model_of_actual_scheme_is_primitive_closed
