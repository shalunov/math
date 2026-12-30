import B2OwnSliceSplit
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


theorem omegaOneGood.rooms (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (u : V.mem γ κ) (g : V.sub κ X) (z : V.sub X (V.app H κ))
    (d : markedRoom V B X s K) (tests : List Formula) (m : V.Map f κ κ) (D : V.obj) :
    ∃ Y J U N Z F T π L A t, roomStretch V κ H γ B X Y K J U N Z F T π L A s t tests ∧
      (∀ i, V.mem i J → V.mem γ i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      rankAgreement V H D J := by
  obtain ⟨β,b,i,bnd⟩ := d.low p h v z u
  obtain ⟨P,pr⟩ := V.cartesian (V.app H κ) (V.app H κ)
  obtain ⟨ops,a,k⟩ := d.plan h v z bnd pr tests
  obtain ⟨A,small,r⟩ := p.realize h v b pr ops a
  obtain ⟨θ,l,sz⟩ := small
  obtain ⟨α,j,w,y⟩ := p.upper h l b
  obtain ⟨e,q,inj⟩ := V.trans sz (sub_bound ((ord_mem h.1.1 j).1 _ w))
  obtain ⟨Q,c⟩ := V.cartesian V.omega κ
  obtain ⟨E,ret⟩ := returnSlot.make V A e (V.app H κ) (V.power Q)
  obtain ⟨R,rel⟩ := twoTests.build V D E (V.app H κ) (V.power Q)
  obtain ⟨J,U,N,Z,F,T,π,L,o,cl,tst⟩ := r α f R j ⟨e,q,inj⟩ m
  have mg (x) (a : V.mem x J) := (ord_mem h.1.1 (o.sub _ a)).1 _ ((ord_mem h.1.1
    (o.sub _ a)).1 _ (cl _ a).1 _ y) _ i
  obtain ⟨agree,reg⟩ := rankAgreement.split h.1.1 v o.sub
    (fun _ x => ⟨(cl _ x).2.1,(cl _ x).2.2.1⟩) c rel tst
  have ret' := returnSlot.returns h.1.1 v o.sub
    (fun _ x => ⟨(cl _ x).1,(cl _ x).2.1,(cl _ x).2.2.1⟩) q inj c ret reg
  obtain ⟨Y,t,S,O,I,G⟩ := k _ _ _ _ _ _ _ _ _ o
  refine ⟨Y,J,U,N,Z,F,T,π,L,A,t,⟨o.towordStretch,d,I,S,O,o.letters,o.rows,?_,?_,G⟩,
    fun _ a => ⟨mg _ a,(cl _ a).2⟩,agree⟩
  · exact fun _ a => o.constants _ (v.mono h.1.1 (below_top b) i _ a)
  intro x a
  obtain ⟨t,w⟩ := o.in_slice g S v i mg b a
  exact ⟨t,w,o.towordStretch.below o.letters ret' p h v ⟨θ,l,sz⟩ a⟩

end IU13B2.Dyadic.InternalTree.Loom
