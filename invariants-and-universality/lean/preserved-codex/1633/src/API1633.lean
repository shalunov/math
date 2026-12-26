import Packing1633
import ExactTransfer1631

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631 IU1632 EastonBV
universe u

variable {B E I : Type u} {X : I → Type u}

/-- A function into the ordinal names respecting and reflecting equality
on every Boolean region, including for new real arguments. -/
def Upper (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  ∃ c : RealName B → Index B (Color κ), ∀ p x y,
    Agree p x y ↔ ∀ i, p ⊓ (c x).piece i = p ⊓ (c y).piece i

def Continuum (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  (cardinalCollapseTruth κ : B) = ⊥ ∧ Lower B κ ∧ Upper B κ

def Extension (π : ∀ i, E → X i) (κ : Cardinal.{u})
    (complexity : ∀ B : Type u, [CompleteBooleanAlgebra B] → Test B I → Prop) : Prop :=
  ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B),
    CCC B ∧ DensityLE B κ ∧ Continuum B κ ∧
    ∃ T : Test B I, Extensional T ∧ complexity B T ∧ Universal π T

def WithFSigma (π : ∀ i, E → X i) (κ : Cardinal.{u}) : Prop :=
  Extension π κ (fun _ _ => FSigma)

def WithBinary (π : ∀ i, E → X i) (κ : Cardinal.{u}) : Prop :=
  Extension π κ (fun _ _ _ => True)

end IU1633
