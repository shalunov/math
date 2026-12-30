import B2UnequalRanks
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

theorem stripLetters.unsettled [Countable V.obj] (k : stripLetters V β ξ U L)
    (l : stripLetters V κ γ A D) (s₁ : V.sub β κ)
    (r : rankTree V π γ κ K J A D T) (h : Grid V π) (v : rankReads V π K J β x y)
    (a₀ : testFamily M p Y b H) (y₀ : realizesPrefixes M b H y) :
    ∃ n w, V.mem n V.omega ∧ V.Map w n ξ ∧
      ∀ q, V.mem q H → ∀ α, ¬denseHeight M γ T (oldLabel M x) b q w α := by
  obtain ⟨Q,o⟩ := rankTree.make V π ξ β K J U L
  obtain ⟨f,m,t⟩ := v.path h k.bank o
  have widen {n g} (a : V.Map g n ξ) : V.Map g n γ :=
    ⟨a.1,fun i u => ⟨(k.widen l s₁ (a.2 i u).1).1,(a.2 i u).2⟩⟩
  have path' i (j : V.mem i V.omega) :
      ∃ w, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f := by
    obtain ⟨w,a,c,p₁,p₂,v₁,v₂,v₃,g₁,g₂,rfl,rfl,rfl,b₁⟩ := t _ j
    exact ⟨w,⟨j,((sectionLevels.read V T x y).2 _ j w).mpr
      ⟨p₁,p₂,_,_,_,g₁,g₂,rfl,rfl,rfl,k.transfer l s₁ o r b₁⟩,widen a⟩,c⟩
  obtain ⟨n,w,⟨i,_,j⟩,c,p'⟩ := a₀.unsettled y₀ (widen m) path'
  exact ⟨n,w,i,⟨j.1,fun i a => ⟨(pair_domain m (show V.atPair f i (V.app w i)
    from c _ (j.2 i a).2)).2,(j.2 i a).2⟩⟩,p'⟩


end IU13B2.Dyadic.InternalTree.Loom
