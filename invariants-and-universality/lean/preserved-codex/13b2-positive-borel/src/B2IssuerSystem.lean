import B2IssuerRelation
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

structure moveSystem (a : actualAlphabet V δ) (H κ θ d R : V.obj) : Prop where
  height : lengthRead V δ (V.app a.H δ) d
  bound : Inaccessible V δ
  critical : V.mem κ δ
  above : V.mem V.omega κ
  rule : issueRule V δ a.H H κ θ d R
  rich : ∀ A, V.mem A (V.app a.H δ) → V.isTrans A → (∃ y, V.mem y A) →
    highIssued a d H κ θ A

variable {a' : actualAlphabet V δ}

theorem actualAlphabet.systems (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, ∀ H, V.sub H (V.app a.H δ) →
      ∃ κ, V.Card κ ∧ ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ R, moveSystem a H κ θ d R := by
  obtain ⟨d,m,q⟩ := a.issued w
  refine ⟨d,?_⟩
  intro B s
  obtain ⟨b,k,g,l,p⟩ := q _ s
  refine ⟨b,g,?_⟩
  intro t u e
  obtain ⟨R,h⟩ := issueRule.exists w.1 a.levelsOk s k l u e m
  exact ⟨R,m,w.1,k,l,h,p _ u e⟩

theorem actualAlphabet.heightAt (a : actualAlphabet V δ) (w : Inaccessible V δ)
    (m : lengthRead V δ (V.app a.H δ) d) (k : V.mem β δ) :
    let E := extension (levyPresentation V δ) a.gen
    let ι := checkInclusion (levyPresentation V δ) a.gen
    ∃ i, E.mem i E.omega ∧ E.app (ι.j d) (E.app a.F i) = ι.j β := by
  intro E ι
  have z := a.levelsOk.ordinals w.1.1 (at_top _ _) _ k
  have u := rank_limit_closed_ordered a.levelsOk w.1.1 (inaccessible_no_last_rank w) z z
  obtain ⟨_,n,_,_,s,v⟩ := a.occurs u
  exact ⟨n,s,by rw [v,lift_app ι m.1 u,m.2 _ _ k u]⟩

theorem moveSystem.total (s : moveSystem a' H κ θ d R) :
    let E := extension (levyPresentation V δ) a'.gen
    let ι := checkInclusion (levyPresentation V δ) a'.gen
    ∀ b, E.mem b (ι.j δ) → ∃ x, E.mem x (ι.j (V.app a'.H δ)) ∧ E.atPair (ι.j R) b x := by
  intro E ι b h
  obtain ⟨β,k,rfl⟩ := (ι.members _ _).mp h
  obtain ⟨i,p,q⟩ := a'.heightAt s.bound s.height k
  have r := a'.levelsOk.ordinals s.bound.1.1 (at_top _ _) _ s.critical
  obtain ⟨n,u,v,l,R',Y,j,m,f,g',w⟩ :=
    s.rich κ r (s.bound.1.1.2.1 _ s.critical) ⟨_,s.above⟩ i p
  have x := (a'.table.1.2 _ u).1
  refine ⟨_,x,(s.rule.lift s.height ι h x).mpr ⟨?_,κ,_,f,_,R',Y,j,m,rfl⟩⟩
  rw [← q,g']
  exact w i v


end IU13B2.Dyadic.InternalTree.Loom
