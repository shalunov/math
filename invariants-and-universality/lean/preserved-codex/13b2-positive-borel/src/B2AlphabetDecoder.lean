import B2StockCut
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

def lengthRead (V : ZFCModel.{0}) (δ B d : V.obj) :=
  V.Map d B δ ∧ ∀ l u, V.mem l δ → V.mem (V.ordered l u) B → V.app d (V.ordered l u) = l

theorem lengthRead.exists (B : V.obj) (w : V.mem x δ) :
    ∃ d, lengthRead V δ B d := by
  obtain ⟨F,r⟩ := V.relate B δ (V.env δ) (fun s =>
    ∀ l u, V.mem l (s 2) → s 0 = V.ordered l u → s 1 = l) (by sets16410)
  change V.Rel B δ F (fun a b => ∀ l u, V.mem l δ → a = V.ordered l u → b = l) at r
  have total : ∀ a, V.mem a B → ∃ b, V.mem b δ ∧
      ∀ l u, V.mem l δ → a = V.ordered l u → b = l := by
    intro a _
    by_cases h : ∃ l u, V.mem l δ ∧ a = V.ordered l u
    · obtain ⟨l,u,m,rfl⟩ := h
      exact ⟨l,m,fun _ _ _ e => (ordered_inj (M := V) e).1⟩
    exact ⟨x,w,fun l u m e => (h ⟨l,u,m,e⟩).elim⟩
  obtain ⟨d,m,l⟩ := select r total
  exact ⟨d,m,fun i u a b => l _ b i u a rfl⟩

theorem lengthRead.local (a : localMove V δ W H κ ℓ θ R Y j A)
    (m : lengthRead V δ (V.app W δ) d) : V.app d a.issue.record = ℓ :=
  m.2 _ _ a.issuer.ellδ a.table

theorem two_below (r : Inaccessible V δ) (k : V.mem κ δ) (b : V.mem β δ) :
    ∃ ℓ, V.mem κ ℓ ∧ V.mem β ℓ ∧ V.mem ℓ δ := by
  rcases r.1.1.2.2 _ _ k b with e|e|e
  · subst β
    exact ⟨_,at_top _ _,at_top _ _,inaccessible_no_last_rank r _ k⟩
  · exact ⟨_,below_top e,at_top _ _,inaccessible_no_last_rank r _ b⟩
  exact ⟨_,at_top _ _,below_top e,inaccessible_no_last_rank r _ k⟩


end IU13B2.Dyadic.InternalTree.Loom
