import B2OwnAlgebraAlgebra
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


def baseWord (V : ZFCModel.{0}) (U o N Z F x a : V.obj) :=
  V.mem x U ∧ V.atPair N x o ∧ V.atPair Z x o ∧ ∃ f, V.atPair F x f ∧ V.atPair f o a

theorem wordStretch.base (r : wordStretch V κ J W U N Z F A T π)
    (g : containsConstants V κ W X A) (u : V.mem a X) :
    ∃ x, baseWord V U V.empty N Z F x a := by
  obtain ⟨f,v,d⟩ := g a u
  have w := V.laws.infinity.1.1
  have t : risingTuple V V.empty κ V.empty :=
    ⟨blankWord V κ,fun _ _ e => (V.laws.empty_spec _ e).elim⟩
  obtain ⟨m,q⟩ := d _ w
  obtain ⟨x,b,l,e,y⟩ := r.code _ _ _ w t v m
  obtain ⟨_,z⟩ := r.supports
  obtain ⟨_,i⟩ := r.symbols
  exact ⟨x,b,l ▸ (r.widths.2 _ b).2,e ▸ (z.2 _ b).2,f,y ▸ (i.2 _ b).2,
    (q _ t) ▸ (m _ t).2.1⟩

theorem wordStretch.base_sample (r : wordStretch V κ J W U N Z F A T π)
    (d : baseWord V U V.empty N Z F x a) (Y H : V.obj) :
    wordSample V U Z F Y H x a := by
  obtain ⟨u,n,z,f,v,w⟩ := d
  refine ⟨u,?_,V.empty,f,V.empty,z,v,?_,w⟩
  · obtain ⟨_,g⟩ := r.supports
    intro t e
    rw [(map_at g e).symm.trans (map_at g z)]
    exact fun _ _ p => (V.laws.empty_spec _ p).elim
  intro t
  exact ⟨fun h => (V.laws.empty_spec _ h).elim,
    fun ⟨_,_,_,_,p,_⟩ => (V.laws.empty_spec _ p).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
