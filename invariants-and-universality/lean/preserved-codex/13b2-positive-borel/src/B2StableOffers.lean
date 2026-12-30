import B2RankIncidence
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

def stableOffers (V : ZFCModel.{0}) (R F P I d : V.obj) :=
  ∀ b, V.mem b V.omega → ∃ e, V.mem e V.omega ∧ V.mem b e ∧
    (∀ j, V.mem j e → V.mem (V.app d (V.app F j)) (V.app d (V.app F e))) ∧
    ∀ k, V.mem k V.omega → V.mem (V.app d (V.app F (V.app I k))) (V.app d (V.app F e)) →
      V.atPair R (V.app P (V.succ k)) (V.app F e)

theorem issuerRun.stable {P' I' : a'.ext.obj} (r : issuerRun a' d R P' I')
    (m : moveSystem a' H κ θ d R)
    (a : V.mem A (V.app a'.H δ)) (l : V.isTrans A) (u : ∃ z, V.mem z A) :
    stableOffers a'.ext (a'.emb.j R) a'.F P' I' (a'.emb.j d) := by
  intro b i
  obtain ⟨n,v,w,ℓ,Y,J,j,x,f,h,t⟩ := m.rich A a l u b i
  refine ⟨n,v,w,?_,?_⟩
  · intro p g
    rw [h]
    exact t _ g
  intro k z e
  unfold issuerRun at r
  rw [← r.step k z] at e
  exact (m.rule.lift m.height a'.emb (r.states.2 _ (a'.ext.laws.infinity.1.2 _ z)).1
    (a'.table.1.2 _ v).1).mpr ⟨e,A,_,f,ℓ,Y,J,j,x,rfl⟩

theorem issuerRun.stable_all {P' I' : a'.ext.obj} (r : issuerRun a' d R P' I')
    (m : moveSystem a' H κ θ d R) :
    stableOffers a'.ext (a'.emb.j R) a'.F P' I' (a'.emb.j d) :=
  r.stable m (a'.levelsOk.ordinals m.bound.1.1 (at_top _ _) _ m.critical)
    (m.bound.1.1.2.1 _ m.critical) ⟨_,m.above⟩

end IU13B2.Dyadic.InternalTree.Loom
