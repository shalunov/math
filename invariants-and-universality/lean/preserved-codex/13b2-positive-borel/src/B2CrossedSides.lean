import B2MovingChallenge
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

def opposed (V E : ZFCModel.{0}) (A B : V.obj → V.obj → Prop)
    (A' B' : E.obj → E.obj → Prop) :=
  (∀ g, ReplyCausal V g → ∃ x, V.mem x (C V) ∧ ¬A x (V.app g x) ∧ B x (V.app g x)) ∧
    ∀ f, LeadCausal E f → ∃ y, E.mem y (C E) ∧ A' (E.app f y) y ∧ ¬B' (E.app f y) y

def sideBlocked (ι : Inclusion V N₀) (γ T U : V.obj) :=
  (∀ d d', dropped V d → dropped N₀ d' →
    opposed V N₀ (fun x y => ordinalProjection V γ T y (V.app d x))
      (fun x y => ordinalProjection V γ U y (V.app d x))
      (fun x y => ordinalProjection N₀ (ι.j γ) (ι.j T) y (N₀.app d' x))
      (fun x y => ordinalProjection N₀ (ι.j γ) (ι.j U) y (N₀.app d' x))) ∨
    opposed V N₀ (ordinalProjection V γ U) (ordinalProjection V γ T)
      (ordinalProjection N₀ (ι.j γ) (ι.j U)) (ordinalProjection N₀ (ι.j γ) (ι.j T))

theorem winning_padding (g : ReplyCausal V k) (q : dropped V d)
    (a : ∀ x, V.mem x (C V) → V.atPair R (V.app k x) (V.app d x)) : won V R := by
  obtain ⟨pad,m,p⟩ := zeroPad_exists V
  obtain ⟨f,u,e⟩ := internal_real_compose m g.1
  refine .inl ⟨f,⟨u,?_⟩,?_⟩
  · intro n l x y v w s
    rw [e _ v,e _ w]
    exact g.2 _ l _ _ (m.2 _ v).1 (m.2 _ w).1 ((p _ v).agrees l (p _ w) s)
  intro y v
  have z := (m.2 _ v).1
  have t := a _ z
  rw [(p _ v).drops v (q.1.2 _ z).1 (q.2 _ z)] at t
  rwa [e _ v]

theorem drop_avoidance {P : V.obj → V.obj → Prop} (q : dropped V d)
    (f : LeadCausal V k)
    (h : ∀ y, V.mem y (C V) → ¬P y (V.app d (V.app k y))) :
    replyWinsOn V (fun x y => ¬P x y) := by
  obtain ⟨g,u,e⟩ := internal_real_compose f.1 q.1
  refine ⟨g,⟨u,?_⟩,?_⟩
  · intro n l x y v w s
    rw [e _ v,e _ w,q.2 _ (f.1.2 _ v).1 _ l,q.2 _ (f.1.2 _ w).1 _ l]
    exact f.2 _ (V.laws.infinity.1.2 _ l) _ _ v w s
  intro x v
  rw [e _ v]
  exact h _ v


end IU13B2.Dyadic.InternalTree.Loom
