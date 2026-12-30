import B2AlphabetDecoder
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

def highStock (a : actualAlphabet V δ) (d₀ H κ θ A : V.obj) :=
  ∃ D, highOffers V δ d₀ D ∧ ∀ i, V.mem i D ↔
    V.mem i δ ∧ issuesAt V δ a.H H κ θ A (V.app a.ρ i)

theorem actualAlphabet.high_ground (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d d₀, lengthRead V δ (V.app a.H δ) d ∧ V.Map d₀ δ δ ∧
    (∀ i, V.mem i δ → V.app d₀ i = V.app d (V.app a.ρ i)) ∧
    ∀ H, V.sub H (V.app a.H δ) → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ A, V.mem A (V.app a.H δ) → V.isTrans A →
        (∃ y, V.mem y A) → highStock a d₀ H κ θ A := by
  obtain ⟨d,m⟩ := lengthRead.exists (V.app a.H δ) w.1.2.1
  obtain ⟨d₀,l,t⟩ := joinMaps a.rankMap m.1
  refine ⟨d,d₀,m,l,t,?_⟩
  intro B s
  obtain ⟨b,k,c,u,v⟩ := a.uniform_moves w s
  refine ⟨b,k,c,u,?_⟩
  intro θ o e A r h p
  obtain ⟨D,q⟩ := a.stock w.1 s k u o e r h p
  refine ⟨D,?_,q⟩
  intro i f
  obtain ⟨ℓ,x,y,z⟩ := two_below w.1 k f
  obtain ⟨R,Y,j,g'⟩ := v _ x z _ o e
  obtain ⟨edge⟩ := g' _ r h p
  obtain ⟨i',i'δ,e'⟩ := a.onto edge.issue.record edge.table
  refine ⟨i',i'δ,(q _).mpr ⟨i'δ,ℓ,R,Y,j,edge,e'⟩,?_⟩
  rwa [t _ i'δ,e',m.local edge]


end IU13B2.Dyadic.InternalTree.Loom
