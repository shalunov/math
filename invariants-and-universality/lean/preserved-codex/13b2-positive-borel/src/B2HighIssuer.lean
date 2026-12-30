import B2HighGround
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

def highIssued (a : actualAlphabet V δ) (d H κ θ A : V.obj) :=
  let ι := checkInclusion (levyPresentation V δ) a.gen
  let E := extension (levyPresentation V δ) a.gen
  ∀ b, E.mem b E.omega → ∃ n, E.mem n E.omega ∧ E.mem b n ∧
    ∃ ℓ R Y j, ∃ m : localMove V δ a.H H κ ℓ θ R Y j A,
      E.app a.F n = ι.j m.issue.record ∧
      E.app (ι.j d) (E.app a.F n) = ι.j ℓ ∧
      ∀ i, E.mem i n → E.mem (E.app (ι.j d) (E.app a.F i)) (ι.j ℓ)

theorem highStock.lift (a : actualAlphabet V δ)
    (l : lengthRead V δ (V.app a.H δ) d) (r : V.Map D δ δ)
    (q : ∀ i, V.mem i δ → V.app D i = V.app d (V.app a.ρ i))
    (s : highStock a D H κ θ A) : highIssued a d H κ θ A := by
  obtain ⟨stock,high,spec⟩ := s
  unfold highIssued
  intro ι E b w
  have eq (i) (v : V.mem i δ) : E.app (ι.j d) (ι.j (V.app a.ρ i)) = ι.j (V.app D i) := by
    rw [q _ v,lift_app ι l.1 (a.rankMap.2 _ v).1]
  obtain ⟨n,x,u,z,v,y,f,h⟩ := a.offers D stock r high (ι.j d) eq b w
  obtain ⟨_,ℓ,R,Y,j,m,p⟩ := (spec x).mp y
  change E.app a.F n = ι.j (V.app a.ρ x) at f
  rw [p] at f
  have val : E.app (ι.j d) (E.app a.F n) = ι.j ℓ := by
    rw [f]
    exact (lift_app ι l.1 (x := m.issue.record) m.table).trans (congrArg ι.j (l.local m))
  refine ⟨n,u,z,ℓ,R,Y,j,m,f,val,?_⟩
  intro i e
  rw [← val]
  exact h i e

theorem actualAlphabet.issued (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, lengthRead V δ (V.app a.H δ) d ∧
    ∀ H, V.sub H (V.app a.H δ) → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ A, V.mem A (V.app a.H δ) → V.isTrans A →
        (∃ y, V.mem y A) → highIssued a d H κ θ A := by
  obtain ⟨d,D,r,l,q,t⟩ := a.high_ground w
  refine ⟨d,r,?_⟩
  intro B s
  obtain ⟨k,c,g,l',p⟩ := t _ s
  exact ⟨k,c,g,l',fun _ o e _ y u z => highStock.lift a r l q (p _ o e _ y u z)⟩


end IU13B2.Dyadic.InternalTree.Loom
