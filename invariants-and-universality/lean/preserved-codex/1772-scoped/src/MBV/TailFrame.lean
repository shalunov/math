import MBV.FixedJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- The checked index set of all infinite cardinals on a tail. The flag
restricts to successors for the product defining C. -/
def CardTail (ρ k : Cardinal.{u}) (onlySucc : Bool) :=
  {i : DeltaCount.Stage ρ // k ≤ ℵ_ i.toOrd.val ∧ ℵ_ i.toOrd.val < ρ ∧
    (onlySucc = true → ∃ a : Cardinal.{u}, ℵ_ i.toOrd.val = succ a)}

def entry {ρ k : Cardinal.{u}} {s : Bool} (i : CardTail ρ k s) : Cardinal.{u} :=
  ℵ_ i.val.toOrd.val

/-- A tuple stays fixed across all coordinates and all refinements. A
cofinal family permits one index to be decided below the given condition. -/
def TupleCover {I : Type u} (P J : Type u) [Preorder P] (b : I → Cardinal.{u})
    (d : PosetRO P) : Prop :=
  ∃ D : J → I → Name (PosetRO P),
    (∀ j i, GraphAt (ordLabel (b i).ord) ⊤ (D j i)) ∧
    ∀ (c : PosetRO P) (U : I → Name (PosetRO P)),
    (∀ i, GraphAt (ordLabel (b i).ord) c (U i)) →
    ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ g : I → Name (PosetRO P),
        ∀ i, EmbeddingAt (ordLabel (b i).ord) (condition q) (U i) (D j i) (g i)

variable {P W X : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- A menu is a subset named by its Boolean membership values.
Enumeration by r slots witnesses the internal size bound. -/
def ShortMenu (r : Cardinal.{u}) (D : X → B) : Prop :=
  ∃ f : DeltaCount.Stage r → X → B,
    (∀ i y z, y ≠ z → Disjoint (f i y) (f i z)) ∧ ∀ y, (⨆ i, f i y) = D y

def MenuBank (P X : Type u) [Preorder P] (r b : Cardinal.{u}) : Prop :=
  ∃ M : DeltaCount.Stage b → X → PosetRO P,
    (∀ j, ShortMenu r (M j)) ∧
    ∀ D : X → PosetRO P, ShortMenu r D →
      (⨆ j, ⨅ y, D y ⇨ M j y) = ⊤

end MixedBV
end
