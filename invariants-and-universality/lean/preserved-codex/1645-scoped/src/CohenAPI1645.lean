import IU1637Cohen
import ExactTransfer1631

/-! §16.4.5. Add(ω,κ), the actual Cohen rows and the cardinality
statement for the internal power set of the checked ω. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1645
open Cardinal IU1631 EastonGround EastonBV EastonBV.Name
universe u

abbrev Add (κ : Cardinal.{u}) := IU1637Cohen.Cond ℵ₀ (Color κ × Color.{u} ℵ₀)
abbrev CohenBA (κ : Cardinal.{u}) := PosetRO (Add κ)

instance addNonempty (κ : Cardinal.{u}) : Nonempty (Add κ) :=
  ⟨IU1637Cohen.blank le_rfl⟩

instance cohenNontrivial (κ : Cardinal.{u}) : Nontrivial (CohenBA κ) :=
  ⟨⟨condition (Classical.arbitrary (Add κ)), ⊥, IU1637Cohen.positive _⟩⟩

/-- The subset of ω with prescribed Boolean membership bits. -/
def realName {B : Type u} [CompleteBooleanAlgebra B] (f : Color.{u} ℵ₀ → B) : Name B :=
  .sup (Color.{u} ℵ₀) (fun i => check (ordLabel (ord.{u} ℵ₀) i)) f

def cohenReal {κ : Cardinal.{u}} (i : Color κ) : Name (CohenBA κ) :=
  realName (fun n => IU1637Cohen.bit ℵ₀ (i,n))

/-- Test all W-names, including names typed as subsets only locally.
The size bounds use arbitrary named enumerating graphs. -/
structure Continuum (κ : Cardinal.{u}) : Prop where
  powerset : ∃ M : Name (CohenBA κ),
    (∀ x : Name (CohenBA κ), mem x M = sub x (check (ordPreset (ord.{u} ℵ₀)))) ∧
    IU1632.Raw.smallValue M κ = ⊤ ∧
    ∀ μ : Cardinal.{u}, μ < κ → IU1632.Raw.smallValue M μ = ⊥
  rows : ∀ i : Color κ, sub (cohenReal i) (check (ordPreset (ord.{u} ℵ₀))) = ⊤
  distinct : ∀ i j : Color κ, i ≠ j → beq (cohenReal i) (cohenReal j) = ⊥
  fresh : ∀ i : Color κ, ∀ x : PSet.{u}, beq (cohenReal i) (check x) = ⊥

structure CohenFacts (κ : Cardinal.{u}) : Prop where
  ccc : DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible (Add κ) _)
  size : #(Add κ) = κ
  transfer : IU1631.Result (CohenBA κ) κ
  cardinals : ∀ μ : Cardinal.{u}, (cardinalCollapseTruth μ : CohenBA κ) = ⊥
  cofinalities : ∀ a : Ordinal.{u}, (ordinalCofinalityDropTruth a : CohenBA κ) = ⊥
  continuum : Continuum κ

end IU1645
end
