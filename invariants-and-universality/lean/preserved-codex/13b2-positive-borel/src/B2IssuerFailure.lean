import B2LiftSink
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

structure issuedEdge (V : ZFCModel.{0}) (A T f : V.obj) where
  δ : V.obj
  W : V.obj
  H : V.obj
  κ : V.obj
  ℓ : V.obj
  θ : V.obj
  R : V.obj
  Y : V.obj
  j : V.obj
  I : V.obj
  K : V.obj
  Z : V.obj
  V₀ : V.obj
  E₁ : V.obj
  E₂ : V.obj
  G : V.obj
  W₀ : V.obj
  q : V.obj
  issuer : NominalIssuer V δ W H κ ℓ θ A R Y j
  edge : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f

def issuedEdge.unread (a : issuedEdge V A T f) (ι : Inclusion V N₀) (Q c : N₀.obj) :=
  ∀ X Y p, Elementary N₀ X Y p → N₀.isTrans X → N₀.isTrans Y →
    N₀.sub (ι.j (V.app a.W a.δ)) X → N₀.atPair p (ι.j A) Q → N₀.sub c p →
      (¬∃ r, NominalOldReading ι a.ℓ a.I a.K a.E₁ p r Y) ∧
      ∀ l, Elementary N₀ (ι.j a.Y) Y l →
        ∃ u, V.sub u a.K ∧ N₀.app p (ι.j u) ≠ N₀.app l (ι.j (V.app a.j u))

theorem issuedEdge.unread_of_block (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (n : ¬NominalOldStep ι A T f Q₀ s₀) : a.unread ι Q₀ s₀ := by
  intro X Y p el tx ty bd aq sub
  have bad : ¬∃ r, NominalOldReading ι a.ℓ a.I a.K a.E₁ p r Y := by
    rintro ⟨r,v⟩
    exact n ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a.issuer,a.edge,
      X,Y,p,r,el,tx,ty,bd,aq,sub,v⟩
  refine ⟨bad,?_⟩
  intro l h
  by_contra g
  apply bad
  exact actual_aligned_relabel ι a.issuer ta tt fm a.edge h ty
    (fun u b => Classical.byContradiction fun t => g ⟨u,b,t⟩)


end IU13B2.Dyadic.InternalTree.Loom
