import B2OwnHeightBelow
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


theorem omegaOneGood.long_model (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (u : V.mem γ κ) (t : V.Product (V.app H κ) (V.app H κ) P)
    (ops : List V.obj) (run : ∀ R ∈ ops, V.Map R P (V.app H κ)) (m : V.Map f κ κ) :
    ∃ A J U N Z F T π L, realizedWords V κ H γ A J U N Z F T π L ops ∧
      (∀ i, V.mem i J → V.mem γ i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      returnsBelow V J A ∧ ∀ i, V.mem i κ → V.mem (V.app π (V.app L i)) κ := by
  obtain ⟨A,s,r⟩ := p.realize h v u t ops run
  obtain ⟨β,b,z⟩ := s
  obtain ⟨α,a,c,d⟩ := p.upper h b u
  have w := V.trans z (sub_bound ((ord_mem h.1.1 a).1 _ c))
  obtain ⟨e,k,j⟩ := w
  obtain ⟨Q,q⟩ := V.cartesian V.omega κ
  obtain ⟨E,l⟩ := returnSlot.make V A e (V.app H κ) (V.power Q)
  obtain ⟨J,U,N,Z,F,T,π,L,R,y,reg⟩ := r α f E a ⟨e,k,j⟩ m
  have ret := returnSlot.returns h.1.1 v R.sub
    (fun i p => ⟨(y i p).1,(y i p).2.1,(y i p).2.2.1⟩) k j q l reg
  refine ⟨A,J,U,N,Z,F,T,π,L,R,?_,ret,
    fun _ w => R.towordStretch.below R.letters ret p h v ⟨β,b,z⟩ w⟩
  exact fun i g => ⟨h.1.1.2.1 _ (R.sub _ g) _ (y _ g).1 _ d,(y i g).2⟩

end IU13B2.Dyadic.InternalTree.Loom
