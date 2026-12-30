import B2MovingOffer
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

theorem movingAction.read {a : actualAlphabet V δ} (c : movingAction a H θ C β u z)
    (q : movingState a H C D) (v : V.mem u D) :
    ∃ b κ A x k' ℓ R Y j, ∃ m : localMove V δ a.H H κ ℓ θ R Y j A,
      u = clockCell V b κ A x ∧ V.mem k' C ∧ V.mem b k' ∧ V.mem β k' ∧
      V.mem κ k' ∧ V.mem k' ℓ ∧ copiedTest m x ∧
      z = movingLetter V ℓ (clockCell V ℓ k' m.T (V.app m.f x)) m.issue.record ∧
      V.mem (clockCell V ℓ k' m.T (V.app m.f x)) D := by
  obtain ⟨b,κ,A,x,k',ℓ,R,Y,j,m,rfl,l,h,w,r,s,p,rfl⟩ := c
  obtain ⟨_,_,_,_,e,_,_,t⟩ := (q _).mp v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := clockCell.unique e
  exact ⟨_,_,_,_,_,_,_,_,_,m,rfl,l,h,w,r,s,p,rfl,
    (q _).mpr ⟨_,_,_,_,rfl,m.issuer.ellδ,l,p.raise t.critical s⟩⟩

def nextIssuerRecord (V : ZFCModel.{0}) (o δ H θ C β u z : V.obj) :=
  ∃ b κ A x k' ℓ T f I K E₁ E₂ y e t j, clockAt V b κ A x u ∧ V.mem k' C ∧
    V.mem b k' ∧ V.mem β k' ∧ V.mem κ k' ∧ V.mem k' ℓ ∧
    recordAt V A T f κ ℓ I K E₁ E₂ e ∧ moveCode V o δ H κ θ A e ∧ V.atPair f x y ∧
    clockAt V ℓ k' T y t ∧ j = V.ordered t e ∧ z = V.ordered ℓ j

theorem nextIssuerRecord.definable (V : ZFCModel.{0}) (o a h t c b u z : Nat) :
    V.D (fun s => nextIssuerRecord V (s o) (s a) (s h) (s t) (s c) (s b) (s u) (s z)) := by
  unfold nextIssuerRecord
  repeat first | apply clockAt.definable | apply recordAt.definable | apply moveCode.definable |
    apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.atom |
    apply ZFCModel.D.atPair | apply ZFCModel.D.orderedEq


end IU13B2.Dyadic.InternalTree.Loom
