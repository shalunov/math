import B2MarkedFork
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

def signedFork (M : Presentation O) (γ T U d e K L X : V.obj) (S : Set V.obj) :=
  ∃ p ∈ S, ∃ b F J H I W B i κ χ j Y O₀ C₀ E₀ S₀ w τ A D P Q ξ,
    V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
    fullSystem V d F e J K ∧ fullSystem V d H e I L ∧ silverAt V sharpEMTheta B w ∧
    silverContext M d J I K L b W B i κ χ j Y O₀ C₀ E₀ S₀ (sharpEMWordPoint V B w) ∧
    stripLetters V κ τ A D ∧ rankTree V d τ κ K J A D P ∧ rankTree V d τ κ L I A D Q ∧
    V.Product V.omega χ ξ ∧
    (markedFork M d J I K L b p W B i κ χ Y C₀ S₀ τ P ξ ∨
      markedFork M d J I K L b p W B i κ χ Y C₀ S₀ τ Q ξ)

theorem comparisonPacket.forked [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (a : silverHolds V (silverEvery sharpEMTheta))
    (h : secondChallenge M γ T U d e K L B X 𝒥 S) :
    signedFork M γ T U d e K L X S := by
  obtain ⟨p,y,b,v,z,_,s⟩ := h
  obtain ⟨F,J,m⟩ := c.first.full
  obtain ⟨H,I,n⟩ := c.second.full
  obtain ⟨W,B',i,κ,χ,j,Y,O₀,C₀,E₀,S₀,w,h₀,t⟩ := silverContext.make a M d J I K L b
  obtain ⟨τ,A,D,l⟩ := stripLetters.make V κ
  obtain ⟨P,r⟩ := rankTree.make V d τ κ K J A D
  obtain ⟨Q,q⟩ := rankTree.make V d τ κ L I A D
  obtain ⟨ξ,o⟩ := V.cartesian V.omega χ
  have k := (sharp_actual_em_tail_sound t.frame.tail).ord _ t.frame.strip.cap
  have f := c.fork_sign z m n k l r q t.frame.strip.strip o
  have fork : ∀ u, IU11121.Forcing.Refines O u p → ∃ r₁ r₂, bitFork M u b r₁ r₂ := by
    intro u g'
    obtain ⟨_,_,x,_⟩ := s _ g'
    exact ⟨_,_,x⟩
  exact ⟨p,y,b,F,J,H,I,W,B',i,κ,χ,j,Y,O₀,C₀,E₀,S₀,w,τ,A,D,P,Q,ξ,
    v,z,m,n,h₀,t,l,r,q,o,f.imp (t.paired fork) (t.paired fork)⟩


end IU13B2.Dyadic.InternalTree.Loom
