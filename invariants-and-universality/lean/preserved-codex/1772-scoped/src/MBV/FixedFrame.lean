import MBV.Join1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- A name for one sequence of palette entries indexed by cf ρ. -/
structure DegreeChoices (P : Type u) [Preorder P] (ρ : Cardinal.{u}) where
  pick : Index ρ → DeltaCount.Stage ρ → PosetRO P
  all : ∀ i, (⨆ k, pick i k) = ⊤
  unique : ∀ i x y, x ≠ y → Disjoint (pick i x) (pick i y)

/-- Only the data of the two-level guest needed in the valency argument.
The chosen arm's incident edges are measured on its actual color piece. -/
structure StarRead (b : V → Cardinal.{u}) (a : DegreeChoices P ρ)
    (X : BooleanSimpleGraph B V) where
  root : V
  arm : Index ρ → V
  edge : ∀ i, X.bit root (arm i) = ⊤
  bound : #{y | X.bit root y ≠ ⊥} ≤ ρ.ord.cof
  short : ∀ i k, #{y | a.pick i k ⊓ X.bit (arm i) y ≠ ⊥} ≤ b k
  leaves : ∀ i k, ∃ e : DeltaCount.Stage (b k) → V, Function.Injective e ∧
    ∀ x, a.pick i k ≤ X.bit (arm i) (e x)

def RegularProtection (P : Type u) [Preorder P] : Prop :=
  ∀ {r ψ : Cardinal.{u}}, ψ.IsRegular → r < ψ → Protects P (DeltaCount.Stage ψ) r

#print axioms RegularProtection
end MixedBV
end
