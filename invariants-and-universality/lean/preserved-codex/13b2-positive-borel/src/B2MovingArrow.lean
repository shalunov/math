import B2IssuerState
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {C D' s' r' b' z' h' l' k' : V.obj}

theorem copiedTest.raise {m : localMove V δ W H κ ℓ θ R Y j A}
    (p : copiedTest m x) (a : V.mem κ A) (s : V.mem k' ℓ) :
    readyStage V δ W H k' m.T (V.app m.f x) := by
  have l := (ord_mem m.issuer.h.1.1 m.issuer.ellδ).1 _ s
  have h := p.next
  have t := m.after _ (m.step.1.2 _ a).1
  exact ⟨h.small,h.trans,t _ (p.bound _ s),h.test,fun _ u => p.bits _ (l _ u),
    fun _ _ u v => p.order _ _ (l _ u) (l _ v)⟩

def movingLetter (V : ZFCModel.{0}) (ℓ D e : V.obj) := V.ordered ℓ (V.ordered D e)

def movingAction (a : actualAlphabet V δ) (H θ C β u z : V.obj) :=
  ∃ b κ A x k' ℓ R Y j, ∃ m : localMove V δ a.H H κ ℓ θ R Y j A,
    u = clockCell V b κ A x ∧ V.mem k' C ∧ V.mem b k' ∧ V.mem β k' ∧
    V.mem κ k' ∧ V.mem k' ℓ ∧ copiedTest m x ∧
    z = movingLetter V ℓ (clockCell V ℓ k' m.T (V.app m.f x)) m.issue.record

theorem issuerFamily.nextCard (p : issuerFamily a' H θ C)
    (o : V.mem κ δ) (l : V.mem β δ) (y : V.mem b δ) :
    ∃ k', V.mem k' C ∧ V.mem b k' ∧ V.mem β k' ∧ V.mem κ k' := by
  obtain ⟨i,u,v,w⟩ := two_below p.bound o l
  obtain ⟨j,r,s,t⟩ := two_below p.bound w y
  obtain ⟨k',e,m,_⟩ := p.unbounded _ t
  have ko := ord_mem p.bound.1.1 ((p.supplies _).mp m).1
  have sub := ko.1 _ e
  exact ⟨k',m,sub _ s,ko.1 _ (sub _ r) _ v,ko.1 _ (sub _ r) _ u⟩


end IU13B2.Dyadic.InternalTree.Loom
