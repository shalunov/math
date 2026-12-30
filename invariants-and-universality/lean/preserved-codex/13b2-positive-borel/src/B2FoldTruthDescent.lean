import B2FoldTruthTransport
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


structure foldedPosition (V : ZFCModel.{0}) (T D Z p k N j T' Q Y i π : V.obj) : Prop where
  descent : internalFold V T D Z p Q k N Y i π
  rank : V.mem Q T
  low : stageLevel V T k Q
  image : stageLevel V T' (V.app j k) (V.app j Q)
  strict : V.mem Q Z
  agrees : ∀ x, V.mem x D → V.mem (V.app j (V.app p x)) (V.app j Q) →
    V.app i x = V.app p x
  pinned : ∀ x, V.mem x D → V.app p x = k → V.app i x = k

theorem stageChart.fixedDescent (r : stageChart V D Z p)
    (h : Inaccessible V η) (v : levels V η H)
    (f₀ : Elementary V (V.app H η) T f) (a : V.isTrans T)
    (e : Elementary V T T' j) (b : V.isTrans T') (m : V.mem k T)
    (w : Inaccessible V (V.app j k)) (z : V.mem Z T)
    (u : V.mem α T') (o : V.Ordinal α)
    (y : stageLevel V T' α (V.app j Z)) (l : V.mem (V.app j k) α)
    (tr : smallTransfer V T k N) :
    ∃ Q Y i π, foldedPosition V T D Z p k N j T' Q Y i π := by
  have c := (innerGround.image h v f₀ a).lists
  obtain ⟨k₀,g⟩ := foldCap.lower e a b c.omega m w
  obtain ⟨Q,q,q₀,t,s',g₀,x,y₀,r₀⟩ := foldCap.image h v f₀ a _ m k₀ g
  have d := (stageTower.shift f₀ (v.trans h.1.1 (at_top _ _)) a
    (rank_omega_mem h v)).mp (stageTower.rank h v)
  obtain ⟨qz,kz⟩ := foldCap.placed e a b m z q q₀ ((stageTower.shift e a b m).mp d) u o y l
  obtain ⟨Y,i,π,fr⟩ := r.foldThrough c (foldLaw.image h v f₀ a) k₀ z g kz tr q t
    (r.target _ qz) s' x y₀ ((foldInj.iff y₀).mp r₀)
  refine ⟨Q,Y,i,π,fr,q,q₀,(stageLevel.image e a b m q).mp q₀,qz,?_,?_⟩
  · intro x n l
    exact fr.chart.agrees _ n ((e.mem_iff (a _ z _ (r.arrow.1.2 _ n).1) q).mp l)
  intro x n l
  exact fr.chart.embedding.2.1 _ _ (fr.chart.chart.arrow.1.2 _ n).1 fr.width
    ((fr.chart.commutes _ n).trans (l.trans fr.fixed.symm))

end IU13B2.Dyadic.InternalTree.Loom
