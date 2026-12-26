import ExactTransfer1631

/-! Boolean semantics for arbitrary output sets, keeping the κ-labels fixed.
The codomain of a label is still the checked ordinal κ. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

def outputDecoder (I : Type u) (κ : Cardinal.{u}) (R D : Name B) : B :=
  ⨅ t : I → Name B, tupleType κ t ⇨
    ((⨆ y, mem y R ⊓ atTuple D t y) ⊓
     (⨅ y, ⨅ z, (atTuple D t y ⊓ atTuple D t z) ⇨ beq y z))

def outputTable (I : Type u) (R A : Name B) : B :=
  Raw.reads I A ⊓ ⨅ i : I, mem (Raw.read A i) R

variable (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R : Name B)

def outputList (τ : Ordinal.{u}) (L : Name B) : B :=
  Raw.reads (τ.ToType × S.decoder) L ⊓
  ⨅ j : τ.ToType, ⨅ d : S.decoder, outputDecoder (S.slot d) κ R (Raw.read L (j,d))

def outputCovers (τ : Ordinal.{u}) (L : Name B) : B :=
  outputList S κ R τ L ⊓
    ⨅ A : Name B, outputTable S.Entry R A ⇨ ⨆ j : τ.ToType, ⨆ F : Name B, S.witness κ L A j F

def outputTruth (τ : Ordinal.{u}) : B := ⨆ L, outputCovers S κ R τ L

theorem ordinal_outputs (τ : Ordinal.{u}) :
    outputTruth S κ (check (ordPreset κ.ord) : Name B) τ = S.listTruth B κ τ := rfl

def outputNumber (p : B) : WithTop Cardinal.{u} :=
  IU1631.System.number (fun τ => p ≤ outputTruth S κ R τ)

end IU1794
end
