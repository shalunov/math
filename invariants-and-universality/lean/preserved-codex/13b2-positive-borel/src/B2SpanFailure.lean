import B2SpanProjections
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

def spanLoss (M : Presentation O) (g : Generic O S) (δ : (extension M g).obj) :=
  let E := extension M g
  ∃ X π f k R N,
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ ¬planeBorel E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair M g X π f k R N ∧ originalSign E R ∧ originalSign E N ∧
    ∃ ξ P Q ζ T U, projectionWitness (levyPresentation E δ) R ξ P Q ∧
      projectionWitness (levyPresentation E δ) N ζ T U ∧
      ((noTable E R ∧ ∀ a : actualAlphabet E δ, sideBlocked a.emb ξ P Q) ∨
        (noTable E N ∧ ∀ a : actualAlphabet E δ, sideBlocked a.emb ζ T U)) ∧
      ∀ a : actualAlphabet E δ, ∃ d, ∀ H, E.sub H (E.app a.H δ) → ∃ κ, E.Card κ ∧
        ∀ θ, E.Ordinal θ → E.mem δ θ → ∃ L F I, moveSystem a H κ θ d L ∧
          issuerRun a d L F I ∧ stableOffers a.ext (a.emb.j L) a.F F I (a.emb.j d) ∧
          localSigns a d L F I R ξ P Q ∧ localSigns a d L F I N ζ T U ∧
          ((noTable E R ∧ policySplit a d L F I ξ P Q) ∨
            (noTable E N ∧ policySplit a d L F I ζ T U))

theorem blockedPair.span {δ : (extension M g).obj}
    (h : blockedPair M g δ) (w : Woodin (extension M g) δ)
    (p : allSignedProjections (extension M g)) : spanLoss M g δ := by
  let E := extension M g
  obtain ⟨X,π,f,k,R,N,a,e,u,l,m,z,q,r,s,_,_,b⟩ := h
  obtain ⟨ξ,P,Q,p₁⟩ := p _ r _ (levyPresentation E δ)
  obtain ⟨ζ,T,U,p₂⟩ := p _ s _ (levyPresentation E δ)
  have y := b.imp And.left And.left
  refine ⟨X,π,f,k,R,N,a,e,u,l,m,z,q,r,s,ξ,P,Q,ζ,T,U,p₁,p₂,
    y.imp (fun j => ⟨j,p₁.forced_side j.failure⟩) (fun j => ⟨j,p₂.forced_side j.failure⟩),?_⟩
  intro v
  obtain ⟨d,c⟩ := v.common w
  refine ⟨d,?_⟩
  intro H g
  obtain ⟨κ,hκ,t⟩ := c H g
  refine ⟨κ,hκ,?_⟩
  intro θ o h
  obtain ⟨L,F,I,sys,run,_,st,localize⟩ := t θ o h
  obtain ⟨a₁,b₁⟩ := localize R ξ P Q p₁
  obtain ⟨a₂,b₂⟩ := localize N ζ T U p₂
  exact ⟨L,F,I,sys,run,st,a₁,a₂,y.imp (fun j => ⟨j,b₁ j.failure⟩)
    (fun j => ⟨j,b₂ j.failure⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
