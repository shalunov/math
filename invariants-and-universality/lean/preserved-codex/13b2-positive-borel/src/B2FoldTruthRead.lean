import B2FoldTruthRules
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
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


theorem foldClosed.read (u : foldClosed V n U W H) (c : codes V n A U)
    (d : codes V n B W) : Closed V n A B U W H := by
  obtain ⟨h,k,s,a,b,p⟩ := u
  have take {C : innerCriterion V} {x y z t x' y' z' t' D E P Q : V.obj}
      (e : V.atPair H D E) (v : innerCut V C x y z t D)
      (w : innerCut V C x' y' z' t' E) (l : innerCut V C x y z t P)
      (m : innerCut V C x' y' z' t' Q) : V.atPair H P Q := by
    rwa [← v.unique l,← w.unique m]
  constructor
  · intro i j l m D E z
    rcases z with ⟨x,y⟩|⟨x,y⟩
    · obtain ⟨_,_,e,v,w⟩ := h _ l _ m
      exact take e v w (innerAtom.cut c l m (by simpa using x))
        (innerAtom.cut d l m (by simpa using y))
    obtain ⟨_,_,e,v,w⟩ := k _ l _ m
    exact take e v w (innerAtom.cut c l m (by simpa using x))
      (innerAtom.cut d l m (by simpa using y))
  · intro D E r P Q x y
    obtain ⟨_,_,e,v,w⟩ := a _ _ r
    exact take e v w (innerMinus.cut x) (innerMinus.cut y)
  · intro D E P Q r t L R x y
    obtain ⟨_,_,e,v,w⟩ := b _ _ r _ _ t
    exact take e v w (innerAnd.cut x) (innerAnd.cut y)
  intro i l D E r P Q x y
  obtain ⟨_,_,e,v,w⟩ := p _ l _ _ r
  exact take e v w (innerProj.cut c (s _ _ r).1 x) (innerProj.cut d (s _ _ r).2 y)

end IU13B2.Dyadic.InternalTree.Loom
