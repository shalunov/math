import B2OwnHeightTransport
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


theorem wordStretch.returned (r : wordStretch V κ J W U N Z F A T π)
    (h : returnsBelow V J A) (l : wordLetters V κ J U Z F L)
    (d : V.mem i κ) (u : V.mem x U) (v : V.mem y U)
    (n : V.app N x = V.app N y) (f : V.app F x = V.app F y)
    (b : frontPiece V (V.app Z x) i P) (c : frontPiece V (V.app Z y) i P)
    (a : V.mem (V.app π x) (V.app π (V.app L i))) :
    V.app π x = V.app π y := by
  obtain ⟨_,g⟩ := r.block
  obtain ⟨X,H,p,q,j,s,z,z',k⟩ := r.towordSystem.triple r.ord g u v (l.map.2 _ d).1
  have e := l.read i d _ _ _ s k
  have m := pair_domain s.map e
  have pj := (r.edge _ _ _ _ _ _ s z k).mp a
  rw [← map_at s.map e] at pj m
  obtain ⟨t,t₀,t₁,_⟩ := s.pull ((r.towordSystem.cover u).mp z.cover)
  obtain ⟨t',t₀',t₁',_⟩ := s.pull ((r.towordSystem.cover v).mp z'.cover)
  obtain ⟨Q,Q₀⟩ := frontPiece.cut V t (V.app H i)
  obtain ⟨Q',Q₁⟩ := frontPiece.cut V t' (V.app H i)
  have eq := (b.transport s r.ord r.sub d m.1 (r.valid _ u).1 t₁ Q₀).unique
    (c.transport s r.ord r.sub d m.1 (r.valid _ v).1 t₁' Q₁)
  subst Q'
  have y₀ := (r.towordSystem.decode u t₁ t₀).mp z.read
  have y₁ := (r.towordSystem.decode v t₁' t₀').mp z'.read
  have y₂ := (r.total _ u _ t₀).2.1
  rw [y₀] at y₂
  have slot := h _ m.2 _ (r.widths.2 _ u).1 _ (r.entry _ u).1 _ _ _ _ t₀
    (show risingTuple V (V.app N x) J t' from n.symm ▸ t₀') Q₀ Q₁ pj y₂
  rw [f] at slot
  exact (r.equal _ _ _ _ _ _ s z z').mpr
    (((r.total _ v _ t₀').2.2 _ slot).symm.trans y₁)

end IU13B2.Dyadic.InternalTree.Loom
