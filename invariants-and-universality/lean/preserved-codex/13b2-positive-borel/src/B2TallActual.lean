import B2TallScale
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


theorem fixedFrame.noContinuousAtCard
    (p₀ : fixedFrame V L I J U F)
    (h : uncountableHeight V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (co : boundedOmega V κ) (sc : scaleClosure V κ)
    (a : Inaccessible V η) (y : V.mem η κ)
    (r₀ : risingStock V W) (cg : Count V G₁)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E) (α : V.obj) :
    ¬fixedDrop V L I J U α := by
  intro dr
  have spans : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ K, NominalSpan V (V.app L k) (V.app L (V.succ m)) j K := by
    intro k m j kw mw p r
    obtain ⟨_,_,_,_,_,_,_,_,_,d⟩ := edges k m j kw mw p r
    exact ⟨_,d.record.span⟩
  obtain ⟨β,bk,m,bound⟩ := p₀.uniformRootAtCard h co v x y cg spans
  obtain ⟨γ,gk,dom⟩ := p₀.ordinalBoundAtCard h v x dr co spans
  obtain ⟨χ,r,s₁⟩ := sc.segment h v x bk gk
  have bm : V.mem β (V.app L V.empty) := by rw [x]; exact v.ordinals h.1.1 (at_top _ _) _ bk
  obtain ⟨ξ,sd⟩ := p₀.regularDescent dr bm s₁ dom
  obtain ⟨w,u⟩ := chartHull.putCount cg
  obtain ⟨P,A,T,f,π,R,c,p⟩ := sd.collapse p₀ bm [w]
  have b := ord_mem h.1.1 bk
  obtain ⟨D,Q,i,s₃⟩ := c.prepareAtCard h v x (b.1 _ m _ a.2.1)
  exact s₃.noInternalDropAtCard h v x a y b m r₀ (u _ _ _ _ c.copy.placed.hull (p _ (by simp))) bound edges

end IU13B2.Dyadic.InternalTree.Loom
