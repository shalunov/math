import B2CrossedPair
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

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

theorem silverContext.from_word
    (m : Marked V α X R β f B T u (decisionRoot M π J I K L b W))
    (a : sharpEMCheck V B w)
    (g : V.Product V.omega V.omega Z) (g' : V.Product V.omega Z W) :
    ∃ i κ χ j U O₀ C₀ E₀ S₀,
      silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ (sharpEMWordPoint V B w) := by
  obtain ⟨δ,Y,o,t,l⟩ := (sharp_marked_actual_packet_in m).1
  obtain ⟨i₁,j₁,t₁,t₂⟩ := silverJoint a m.addresses.square.1 m.addresses.ord
  obtain ⟨i₂,j₂,t₃,t₄⟩ := silverJoint a V.omega_ord o
  have gd := sharp_actual_em_tail_sound a
  obtain ⟨i,r,e₁,e₂⟩ := silverJoint a (gd.ord _ j₁) (gd.ord _ j₂)
  have hi := (gd.ord _ r).1
  have d := hi _ e₂ _ t₄
  obtain ⟨κ,χ,s₁⟩ := silverStrip.make a r
  obtain ⟨j,U,O₀,C₀,E₀,S₀,s₂⟩ := silverFrame.make a s₁
  have oj := s₂.cut.1.1
  have dj := oj.1 _ s₂.high _ ((gd.ord _ s₁.cap).1 _ s₁.above _ d)
  have u₀ := sharp_actual_em_order_last s₂.cut.1.2
  obtain ⟨_,_,mark,y⟩ := a.1
  have tr := (sharp_actual_em_history_mark mark oj (y _ s₂.top).2.1 u₀).1
  exact ⟨i,κ,χ,j,U,O₀,C₀,E₀,S₀,s₂,⟨Z,g,g'⟩,
    sharp_marked_last_monotone o oj t u₀ (.inr dj) _ l,tr,α,X,R,β,f,T,u,hi _ e₁ _ t₁,
    hi _ e₁ _ t₂,hi _ e₂ _ t₃,m⟩

end IU13B2.Dyadic.InternalTree.Loom
