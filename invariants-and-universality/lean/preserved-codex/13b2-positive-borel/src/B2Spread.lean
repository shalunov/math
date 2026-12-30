import B2ReweightedSections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

def spread (M : Presentation O) (π J I K L b : V.obj) :=
  ∀ κ γ A D P Q, stripLetters V κ γ A D →
    rankTree V π γ κ K J A D P → rankTree V π γ κ L I A D Q →
    ∀ χ ξ, longStrip V χ κ → V.Product V.omega χ ξ →
      ∀ Y, Count V Y → stripEscape M γ ξ P V.empty b Y ∨ stripEscape M γ ξ Q V.empty b Y

theorem spread.product (h : stripLetters V κ γ A D) (s₁ : V.Product V.omega κ ξ) :
    γ = ξ := V.laws.ext _ _ (fun a => (h.product a).trans (s₁ a).symm)

theorem comparisonPacket.must_spread [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (g₀ : forcesGap M γ T U (oldLabel M V.empty) b p)
    (h₁ : fullSystem V d F e J K) (h₂ : fullSystem V d H e I L) :
    spread M d J I K L b := by
  intro κ ζ A D P Q l r₁ r₂ χ ξ m v Y s₁
  obtain ⟨ξ',A',D',k⟩ := stripLetters.make V χ
  obtain rfl := spread.product k v
  obtain ⟨t,u⟩ := c.reweighted g₀ l h₁ h₂ r₁ r₂
  obtain ⟨y,r,h⟩ := groundEscape M g₀.1 s₁ b
  have z := digit_is_real V.laws.infinity.1.1
  by_cases a : V.atPair R V.empty y
  · have q := (c.trees.2.2.1 _ _ z r).mp a
    exact .inl (k.escape l m.1 r₁ h₁.base.1 (m.ranks h₁.base q) (fun f => h _ _ _ f t))
  have q := (c.trees.2.2.2.1 _ _ z r).mp a
  exact .inr (k.escape l m.1 r₂ h₂.base.1 (m.ranks h₂.base q) (fun f => h _ _ _ f u))

theorem comparisonPacket.spread_gate [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (h : secondChallenge M γ T U d e K L B X 𝒥 S) :
    ∃ p ∈ S, ∃ b F J H I, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      fullSystem V d F e J K ∧ fullSystem V d H e I L ∧ spread M d J I K L b ∧
      ∀ q, IU11121.Forcing.Refines O q p → ∃ r s, bitFork M q b r s ∧
        ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s := by
  obtain ⟨p,y,b,k,z,_,l⟩ := h
  obtain ⟨F,J,v⟩ := c.first.full
  obtain ⟨H,I,w⟩ := c.second.full
  refine ⟨p,y,b,F,J,H,I,k,z,v,w,c.must_spread z v w,?_⟩
  intro q r
  obtain ⟨_,_,s₁,_,_,d₀⟩ := l _ r
  exact ⟨_,_,s₁,d₀⟩

end IU13B2.Dyadic.InternalTree.Loom
