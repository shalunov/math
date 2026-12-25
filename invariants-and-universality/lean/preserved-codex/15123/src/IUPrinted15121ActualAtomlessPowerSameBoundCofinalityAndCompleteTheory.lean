import IUPrinted15121ActualAtomlessEnlargementByStoneTimesCantor
import IUPrinted15121ActualAtomlessPowerElementaryEmbeddingsAndFiniteFormulaRepresentatives
import IUPrinted15121ActualAffinePowerElementaryByFiniteSupportPermutation

open Set FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G] [Finite A]

/-- This exact class of actual atomless Boolean powers is cofinal among
the native residual algebras and keeps either given infinite cap. -/
theorem actual_residual_enlargement_to_atomless_power_preserves_bound
    (hG : IsResidualOf σ A G) (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hGκ : #G ≤ κ) :
    ∃ C : BooleanCarrier.{u}, #C.Carrier ≤ κ ∧ #(BooleanPower C.Carrier A) ≤ κ ∧
      (∀ a : C.Carrier, ¬ IsAtom a) ∧
      ∃ j : Hom σ G (BooleanPower C.Carrier A), Function.Injective j.toFun := by
  obtain ⟨B,hB,_,e,he⟩ := residual_enlarges_to_booleanPower_at_same_bound hG κ hκ hGκ
  obtain ⟨C,ci,hC,hN,hAt,j,hj⟩ :=
    ActualAtomlessEnlargement.actual_atomless_enlargement_at_bound κ hκ hB
  let _ : BooleanAlgebra C := ci
  let _ : Nontrivial C := hN
  let D : BooleanCarrier.{u} := { Carrier := C, instBoolean := ci, instNontrivial := hN }
  refine ⟨D,hC,booleanPower_card_le_infinite κ hκ hC,fun a ha => ?_,
    BooleanPower.compose (booleanPowerHomOfBooleanHom j) e,
    (booleanPowerHomOfBooleanEmbedding_injective (σ := σ) j hj).comp he⟩
  obtain ⟨b,hb,hlt⟩ := hAt a ha.1
  exact hb (ha.2 b hlt)

theorem actual_residual_embeds_in_atomless_power (hG : IsResidualOf σ A G) :
    ∃ C : BooleanCarrier.{u}, (∀ a : C.Carrier, ¬ IsAtom a) ∧
      ∃ j : Hom σ G (BooleanPower C.Carrier A), Function.Injective j.toFun := by
  obtain ⟨C,_,_,ha,j,hj⟩ := actual_residual_enlargement_to_atomless_power_preserves_bound
    hG (max (Cardinal.mk G) Cardinal.aleph0) (le_max_right _ _) (le_max_left _ _)
  exact ⟨C,ha,j,hj⟩

variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C] [Nontrivial B] [Nontrivial C]

/-- Every two genuine atomless Boolean powers satisfy the exact same
original-language theory; no assumed target-model realization. -/
theorem actual_atomless_powers_same_complete_theory
    (hB : ∀ a : B, ¬ IsAtom a) (hC : ∀ a : C, ¬ IsAtom a) :
    σ.actualFirstOrderLanguage.completeTheory (BooleanPower B A) =
      σ.actualFirstOrderLanguage.completeTheory (BooleanPower C A) := by
  ext φ
  change FirstOrder.Language.BoundedFormula.Realize φ (default : Empty → BooleanPower B A) Fin.elim0 ↔
    FirstOrder.Language.BoundedFormula.Realize φ (default : Empty → BooleanPower C A) Fin.elim0
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  obtain ⟨q,_⟩ := StonePoint.point_of_nonzero (show (⊤ : C) ≠ ⊥ from top_ne_bot)
  have he : occupiedTuplePatterns (Sum.elim (default : Empty → BooleanPower B A) Fin.elim0) =
      occupiedTuplePatterns (Sum.elim (default : Empty → BooleanPower C A) Fin.elim0) := by
    ext x
    constructor
    · intro _
      exact ⟨q,funext (fun i => by cases i with
        | inl i => exact Empty.elim i
        | inr i => exact Fin.elim0 i)⟩
    · intro _
      exact ⟨p,funext (fun i => by cases i with
        | inl i => exact Empty.elim i
        | inr i => exact Fin.elim0 i)⟩
  exact actual_bounded_formula_realize_of_same_occupied
    (actualAtomlessSource_extendsOccupiedPatterns hB) (actualAtomlessSource_extendsOccupiedPatterns hC)
    φ default default Fin.elim0 Fin.elim0 he

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_residual_enlargement_to_atomless_power_preserves_bound
#print axioms InvariantsUniversality.ResidualDetector.actual_atomless_powers_same_complete_theory
