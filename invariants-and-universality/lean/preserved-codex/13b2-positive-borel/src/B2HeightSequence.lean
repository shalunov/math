import B2HighIssuer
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

structure risingPlay (V : ZFCModel.{0}) (R F P I d δ : V.obj) : Prop where
  states : V.Map P V.omega δ
  choices : choiceRun V R F P I d
  taken : ∀ n, V.mem n V.omega → V.atPair R (V.app P n) (V.app F (V.app I n))
  step : ∀ n, V.mem n V.omega → V.app P (V.succ n) = V.app d (V.app F (V.app I n))

theorem risingPlay.construct (a : moveAlphabet V D F) (m : V.Map d D δ)
    (t : ∀ i, V.mem i δ → V.isTrans i)
    (all : ∀ i, V.mem i δ → ∃ x, V.mem x D ∧ V.atPair R i x)
    (gt : ∀ i x, V.mem i δ → V.mem x D → V.atPair R i x → V.mem i (V.app d x))
    (start : V.mem b δ) :
    ∃ P I, risingPlay V R F P I d δ ∧ V.app P V.empty = b := by
  obtain ⟨J,L,j,l,u⟩ := a.2 δ R all
  obtain ⟨f,g,r⟩ := joinMaps l m
  obtain ⟨P,p,c⟩ := V.iterate g start
  obtain ⟨I,i,e⟩ := sequence_of_choices p j
  have hit (n) (w : V.mem n V.omega) := u _ (p.2 _ w).1
  have val (n) (w : V.mem n V.omega) : V.app L (V.app P n) = V.app F (V.app I n) := by
    rw [e _ w,(hit _ w).2.1]
  have next (n) (w : V.mem n V.omega) : V.app P (V.succ n) = V.app d (V.app F (V.app I n)) := by
    have h := p.2 _ w
    rw [map_at p (c.2 _ _ _ _ h.2 (g.2 _ h.1).2 rfl),r _ h.1,val _ w]
  refine ⟨P,I,⟨p,choiceRun.from_steps i a.1 m ?_ ?_ ?_,?_,next⟩,map_at p c.1⟩
  · intro n w
    rw [e _ w]
    exact (hit _ w).1
  · intro n w
    exact t _ (m.2 _ (a.1.2 _ (i.2 _ w).1).1).1
  · intro n w
    rw [← next _ w,← val _ (V.laws.infinity.1.2 _ w)]
    have h := (p.2 _ (V.laws.infinity.1.2 _ w)).1
    exact gt _ _ h (l.2 _ h).1 (u _ h).2.2
  intro n w
  rw [← val _ w]
  exact (hit _ w).2.2


end IU13B2.Dyadic.InternalTree.Loom
