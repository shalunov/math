import MBV.BdRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "D" => DegCode ρ
local notation "A" => S θ


abbrev Branch (ρ θ : Cardinal.{u}) := S θ ⊕ (S ρ × S (succ θ))
structure Layout (ρ θ : Cardinal.{u}) where
  base : (S ρ) → (S (succ θ)) → (S ρ)
  child : (S ρ) → Branch ρ θ → (S ρ)
  par : (S ρ) → (S ρ)
  ht : (S ρ) → ℕ
  tag : (S ρ) → (S (succ θ))
  path : (S ρ) → List (S θ)
  first : ∀ x t, par (base x t) = base x t
  baseInj : ∀ x t y u, base x t = base y u → x = y ∧ t = u
  childInj : ∀ i, Function.Injective (child i)
  prev : ∀ i b, par (child i b) = i
  ne : ∀ i b, child i b ≠ i
  lower : ∀ i, par i ≠ i → ht (par i) < ht i
  beginAt : ∀ x t, tag (base x t) = t ∧ path (base x t) = []
  extend : ∀ i a, tag (child i (.inl a)) = tag i ∧ path (child i (.inl a)) = a :: path i
  renew : ∀ i v t, tag (child i (.inr (v,t))) = t ∧ path (child i (.inr (v,t))) = []

abbrev Field (ρ θ : Cardinal.{u}) := DegCode ρ ⊕ S θ
abbrev Table (P : Type u) [Preorder P] (ρ θ : Cardinal.{u}) :=
  List (S θ) → Field ρ θ → PosetRO P

structure Bodies (P : Type u) [Preorder P] (ρ θ : Cardinal.{u}) where
  data : (S (succ θ)) → Table P ρ θ
  pick : Table P ρ θ → (S (succ θ)) → (PosetRO P)
  all : ∀ F, (⨆ t, pick F t) = ⊤
  once : ∀ F t u, t ≠ u → Disjoint (pick F t) (pick F u)
  read : ∀ F t w a, pick F t ⊓ F w a = pick F t ⊓ data t w a
#print axioms Layout
#print axioms Bodies
end Wood
end MixedBV
end
