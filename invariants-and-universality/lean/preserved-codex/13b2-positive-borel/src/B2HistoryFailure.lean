import B2IssuerFailure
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

def historyBreak (ι : Inclusion V N₀) (L I J B i j f : V.obj) (π Q c : N₀.obj)
    (a : issuedEdge V (V.app L i) (V.app L j) f) :=
  ∀ X Y p l, Elementary N₀ X Y p → N₀.isTrans X → N₀.isTrans Y →
    N₀.sub (ι.j (V.app a.W a.δ)) X → N₀.atPair p (ι.j (V.app L i)) Q →
      Elementary N₀ (ι.j a.Y) Y l → NominalHistory ι L I J B i π c p →
      ∃ u, V.sub u a.K ∧ N₀.app p (ι.j u) ≠ N₀.app l (ι.j (V.app a.j u))

theorem issuedEdge.breaks_history (a : issuedEdge V (V.app L i) (V.app L j) f)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (sub : V.sub B V.omega) (ib : V.mem i B)
    (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (u : a.unread ι Q₀ s₀) : historyBreak ι L I J B i j f π₀ Q₀ s₀ a := by
  intro X Y p l el tx ty bd aq le hist
  have b := actual_aligned_history ι orig fw tr lm sub ib root pos el tx ty aq hist
  exact (u _ _ _ el tx ty bd aq b).2 l le


end IU13B2.Dyadic.InternalTree.Loom
