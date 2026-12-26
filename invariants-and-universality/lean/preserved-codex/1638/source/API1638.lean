import ExactTransfer1631
import IU1637Cohen
import UniformArrayArityExact

/-! §16.3.8. The ground arrays and palettes are those of the checked arity
theorem. For finite arity all inputs are checked tuples. Each value or label
is one complete partition, the ordinal-name normal form of §16.3.1. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u

abbrev RO (θ : Cardinal.{u}) := PosetRO (Cohen ℵ₀ θ)
abbrev AddRO (θ : Cardinal.{u}) := PosetRO (AddPoset ℵ₀ θ)
abbrev Named (B : Type u) [CompleteBooleanAlgebra B] (r : ℕ) (a : Cardinal.{u}) (X : Type u) :=
  (Fin r → Slot a) → Index B X
abbrev Labels (B : Type u) [CompleteBooleanAlgebra B] (r : ℕ) (a b : Cardinal.{u}) :=
  Fin r → Slot a → Index B (Slot b)

variable {B X J : Type u} [CompleteBooleanAlgebra B]
  {r : ℕ} {a b θ : Cardinal.{u}}

/-- The forced equation on a labelled rectangle. Test every common refinement
of the same p, the same tuple of label decisions and the target cell. -/
def Reads (p : B) (H : Named B r b X) (A : Named B r a X) (f : Labels B r a b) : Prop :=
  ∀ (x : Fin r → Slot a) (t : Fin r → Slot b) (z : X) (q : B), q ≤ p →
    (∀ i, q ≤ (f i (x i)).piece (t i)) → q ≤ (A x).piece z → q ≤ (H t).piece z

/-- Below each positive refinement, one index and the entire family of
labels work on a further positive condition for the whole target. -/
def Covers (a : Cardinal.{u}) (p : B) (H : J → Named B r b X) : Prop :=
  ∀ (A : Named B r a X) (q : B), ⊥ < q → q ≤ p →
    ∃ (j : J) (f : Labels B r a b) (s : B), ⊥ < s ∧ s ≤ q ∧ Reads s (H j) A f

def Budget (p : B) (r : ℕ) (a b : Cardinal.{u}) (X : Type u) (τ : Cardinal.{u}) : Prop :=
  ∃ J : Type u, #J ≤ τ ∧ ∃ H : J → Named B r b X, Covers a p H

def U (p : B) (r : ℕ) (a b : Cardinal.{u}) (X : Type u) : Cardinal.{u} :=
  sInf {τ | Budget p r a b X τ}

def CoverBudget (θ b a τ : Cardinal.{u}) : Prop :=
  ∃ J : Type u, #J ≤ τ ∧ ∃ S : J → Set (Slot θ), (∀ j, #(S j) ≤ b) ∧
    ∀ Y : Set (Slot θ), #Y ≤ a → ∃ j, Y ⊆ S j

def C (θ b a : Cardinal.{u}) : Cardinal.{u} :=
  sInf {τ | CoverBudget θ b a τ}

def price (θ b a : Cardinal.{u}) : Cardinal.{u} :=
  max (ArrayNumber 2 a b (Slot b)) (C θ b a)

/-- Native interface for the omitted-coordinate argument at ρ = ω.
S is the fixed support of this host. The probes may have new labels.
The conclusion only locates the requested ground rows in the projection. -/
def Omission (θ b a : Cardinal.{u}) : Prop :=
  ∀ (H : Slot b → Slot b → RO θ) (S : Set (Word ℵ₀ θ)), #S ≤ b →
    (∀ i j, Supported (coords S) (H i j)) →
    ∀ Y : Set (Slot θ), #Y ≤ a →
    ∀ (p : Cohen ℵ₀ θ)
      (f : ↥Y × Slot (Order.succ ℵ₀) → Index (RO θ) (Slot b))
      (g : Slot ℵ₀ → Index (RO θ) (Slot b)),
      (∀ y j n i k, condition p ⊓ (f (y,j)).piece i ⊓ (g n).piece k ⊓
        W y.val j n ≤ H i k) →
      (∀ y j n i k, condition p ⊓ (f (y,j)).piece i ⊓ (g n).piece k ⊓
        (W y.val j n)ᶜ ≤ (H i k)ᶜ) →
      Y ⊆ Prod.fst '' S

/-- Both numbers on the original labels. The budget equivalences include
attainment and exclusion of every shorter family on every nonzero piece. -/
structure Spectrum (p : B) (r : ℕ) (a b θ : Cardinal.{u}) : Prop where
  binary : U p r a b Bitslot.{u} = price θ b a
  full : U p r a b (Slot b) = price θ b a
  binary_iff : ∀ τ, Budget p r a b Bitslot.{u} τ ↔ price θ b a ≤ τ
  full_iff : ∀ τ, Budget p r a b (Slot b) τ ↔ price θ b a ≤ τ

end IU1638
