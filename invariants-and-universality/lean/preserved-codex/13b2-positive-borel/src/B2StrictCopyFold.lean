import B2StrictCopyPrescribed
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


theorem rankMargin.innerFold (r : rankMargin V X B (V.app j Z) α)
    (h : strictCarrier V B) (e : innerEmbedding V T B j)
    (z : V.mem Z T) (t : stageChart V A Z p) (m : V.mem k T)
    (w : Inaccessible V (V.app j k)) (b : V.mem (V.app j k) α)
    (tr : smallTransfer V T k N) :
    ∃ Q Y i π, foldedPosition V T A Z p k N j B Q Y i π := by
  have c := (h.pull e z).close
  obtain ⟨k₀,g⟩ := e.width h m w
  obtain ⟨Q,q,q₀,l,v₁,g₀,x,y₀,r₀⟩ := c.2.2.1 k m k₀ g
  have iq : stageLevel V B (V.app j k) (V.app j Q) :=
    (e.read (stageLevel.ticket V 0 1) (push k (V.env Q)) (by rintro (_|n); exact m; exact q)).mp q₀
  have qz := (e.member q z).mp
    (r.closure.2.2.2.1.compare r.height r.ord r.strict r.level b (e.map.2 _ q).1 iq)
  have kz := (e.member m z).mp (r.level.ordinalSub r.ord r.trans r.height _ b)
  obtain ⟨Y,i,π,fr⟩ := t.foldThrough (c.lists e.tx) c.2.1 k₀ z g kz tr q l
    (t.target _ qz) v₁ x y₀ ((foldInj.iff y₀).mp r₀)
  refine ⟨Q,Y,i,π,fr,q,q₀,iq,qz,?_,?_⟩
  · intro x n y
    exact fr.chart.agrees _ n ((e.member (e.tx _ z _ (t.arrow.1.2 _ n).1) q).mp y)
  intro x n y
  exact fr.chart.embedding.2.1 _ _ (fr.chart.chart.arrow.1.2 _ n).1 fr.width
    ((fr.chart.commutes _ n).trans (y.trans fr.fixed.symm))

end IU13B2.Dyadic.InternalTree.Loom
