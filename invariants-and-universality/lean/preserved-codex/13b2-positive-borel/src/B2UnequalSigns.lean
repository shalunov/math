import B2UnequalTuples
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

theorem comparisonPacket.fork_sign [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (g₀ : forcesGap M γ T U (oldLabel M V.empty) b p)
    (h₁ : fullSystem V d F e J K) (h₂ : fullSystem V d H e I L)
    (o : V.Ordinal κ) (l : stripLetters V κ τ A D)
    (r₁ : rankTree V d τ κ K J A D P) (r₂ : rankTree V d τ κ L I A D Q)
    (m : longStrip V χ κ) (v : V.Product V.omega χ ξ) :
    splitTuple M τ P (oldLabel M V.empty) b p χ ξ ∨
    splitTuple M τ Q (oldLabel M V.empty) b p χ ξ := by
  obtain ⟨ξ',A',D',k⟩ := stripLetters.make V χ
  obtain rfl := spread.product k v
  have inc : V.sub ξ' τ := fun _ x => (k.widen l m.1 x).1
  obtain ⟨t,u⟩ := c.reweighted g₀ l h₁ h₂ r₁ r₂
  obtain ⟨X₀,i,j,a₀⟩ := m.firstBlock
  obtain ⟨Z₀,w₀⟩ := V.cartesian V.omega X₀
  have z := StemCode.count_product w₀ (sub_bound (fun _ s => s)) j
  obtain ⟨Y,y,f₀⟩ := pairColors M τ P Q (oldLabel M V.empty) b z
  obtain ⟨_,s₁,s₂,s₃⟩ := denseColor.trim M p Y y
  obtain ⟨_,s₄⟩ := s₂.walk g₀.1 s₁ b
  obtain ⟨_,s₅⟩ := s₄.family
  obtain ⟨y₀,a⟩ := s₅.sample
  have first := digit_is_real V.laws.infinity.1.1
  by_cases w : V.atPair R V.empty y₀
  · have q := (c.trees.2.2.1 _ _ first a.1).mp w
    exact .inl (s₅.split_tuple o m.1 inc v w₀ i a₀ t
      (fun _ _ _ h₀ h₁' h₂' => s₃ _ (f₀ _ _ _ h₀ h₁' (.inl h₂')))
      (k.unsettled l m.1 r₁ h₁.base.1 (m.ranks h₁.base q) s₅ a))
  have q := (c.trees.2.2.2.1 _ _ first a.1).mp w
  exact .inr (s₅.split_tuple o m.1 inc v w₀ i a₀ u
    (fun _ _ _ h₀ h₁' h₂' => s₃ _ (f₀ _ _ _ h₀ h₁' (.inr h₂')))
    (k.unsettled l m.1 r₂ h₂.base.1 (m.ranks h₂.base q) s₅ a))


end IU13B2.Dyadic.InternalTree.Loom
