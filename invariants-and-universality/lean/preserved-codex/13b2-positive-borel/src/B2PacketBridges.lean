import B2SectionChallenge
import SharpActualEMSilverBridges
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

def packetBarrier (V : ZFCModel.{0}) (A γ : V.obj) (H : V.obj → Prop) :=
  ∃ k v W Q D E S, SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
    sharpEMCutFrame V A v W Q D E S ∧
    ∀ d, V.Ordinal d → ∃ σ L Y F t X,
      SharpEMRealizationTest V A γ k v σ L Y H ∧
      V.Map F (V.succ d) t ∧ sharpEMAccum V H t ∧
      (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
        sharpEMRealizingLevel V A γ σ σ L L (V.app F h) t X) ∧
      (∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l → V.mem (V.app F h) (V.app F l)) ∧
      ∀ G : SharpEMDecoder V,
        (∀ i r K Z O C N P R C' N' P',
          sharpEMRealizingLevel V A γ σ σ L L i r Z →
          sharpEMCutFrame V A i K O C N P → sharpEMCutFrame V A r Z R C' N' P' →
          sharpEMNegativeClosed G K Z R P' ∧
            ∀ c a, V.mem c C → V.mem a N → (V.atPair P c a ↔ V.atPair P' c a)) ∧
        (sharpEMVerticalGap G A γ σ L Y v W Q S H ∨ sharpEMFrontTrial G A Y W Q E S)

theorem failedTrials.barrier (h : failedTrials V A γ 𝒥) : packetBarrier V A γ 𝒥 := by
  obtain ⟨k,v,W,Q,D,E,S,r,s,u,g,b⟩ := h
  refine ⟨k,v,W,Q,D,E,S,r,s,u,g,?_⟩
  intro d o
  obtain ⟨σ,L,Y,F,t,X,q,m,a,p,j,w⟩ := b d o
  refine ⟨σ,L,Y,F,t,X,q,m,a,p,j,?_⟩
  intro G
  refine ⟨?_,(w G).imp (q.vertical_gap G g).mp (q.changed_front G g).mp⟩
  intro i r K Z O C N P R C' N' P' l f g'
  exact ⟨q.local_closed G l f g',q.local_truth G l f g'⟩

theorem rejectedRoot.barrier (r : rejectedRoot V x) (c : sharpEMCodes V A x)
    (o : V.Ordinal γ) (z : V.sub A γ)
    (t : forcingTail V (sharpLiteralConstructible V A) 𝒥 (fun y => y = A) γ) :
    packetBarrier V A γ 𝒥 :=
  (r.all_trials c o z t).barrier

end IU13B2.Dyadic.InternalTree.Loom
