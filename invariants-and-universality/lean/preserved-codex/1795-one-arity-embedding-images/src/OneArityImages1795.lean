import OrdinaryImages1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}

/-- A consequence of the original ordinary host construction at a fixed
arity. There is no construction of a guest or of a bank of guests. -/
def ImagesBySets {Poset : Type u} [Preorder Poset] (e : Presentation Poset B)
    (κ θ : Cardinal.{u}) (flag : Bool) (n : ℕ) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Poset g) ∧
    ∀ g, GenericSet M Poset g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M Poset g) κ ∧ SetInitial (U M Poset g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M Poset g) κ →
        WeightResult M (U M Poset g) κ θ ∧ AtArity M (U M Poset g) κ θ n)

open scoped Ordinal

theorem one_arity_images_17_9_5 (n : ℕ) (hn : 2 ≤ n) :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        ImagesBySets (regular (Add k)) k (ℵ_ ω) true n) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ ImagesBySets (positive B) κ t false n) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧
        ImagesBySets (regular (Add κ)) κ t true n) := by
  obtain ⟨jump,all⟩ := ordinary_weight_roster_17_9_5.{u}
  constructor
  · intro h
    obtain ⟨k,s⟩ := jump h
    exact ⟨k,ordinary_embedding_images_17_9_5 hn s⟩
  intro κ hk hs hc
  obtain ⟨b,k,s⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,k,ordinary_embedding_images_17_9_5 hn s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,ordinary_embedding_images_17_9_5 hn t⟩

end IU1795.Ordinary.Images
end
