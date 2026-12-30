import B2OwnWordBegin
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


theorem jointState.mark (G : SharpEMDecoder V)
    (read : SharpEMReads G X B E D I T R W)
    (s : jointState V V.omega V.empty X G.C T x y z Z a b) :
    V.mem x B ↔ V.mem y B := by
  obtain ⟨e,k,p⟩ := markQuery.make G .bot
  have q := s.2.2.1 _ (p.code 2)
  rwa [p.mark read s.1,p.mark read s.2.1,map_at s.1 s.2.2.2.1,map_at s.2.1 s.2.2.2.2.1] at q

theorem markTower.homogeneous (h : markTower V κ B F X)
    (g : goodMarkedSet V κ B X J)
    (c : ∀ y, V.mem y B ↔ V.mem y κ ∧ addressBit V κ γ V.omega V.empty D y)
    (d : V.mem i J) (r : V.mem γ i)
    (a : V.mem x γ) (nw : V.mem n V.omega) (u : n ≠ V.empty)
    (p : markedTuple V J i n z) (q : markedTuple V J i n Z) :
    V.atPair D x z ↔ V.atPair D x Z := by
  have o := h.regular.1.1
  have w := g.ordinals _ d
  have dr := o.1 _ w _ r
  have v := o.1 _ dr _ a
  have word {z} (p : markedTuple V J i n z) : digitWord V κ γ n z := by
    refine ⟨⟨⟨p.1.1,fun _ l => ⟨g.ordinals _ (p.1.2 _ l).1,(p.1.2 _ l).2⟩⟩,p.2.2⟩,?_⟩
    intro t j y
    obtain ⟨l,s⟩ := pair_domain p.1 y
    have m := g.ordinals _ s
    refine ⟨?_,h.closed m (g.cuts _ s)⟩
    rcases o.2.2 _ _ w m with e|e|e
    · exact e ▸ r
    · exact o.2.1 _ m _ e _ r
    exact (p.2.1 _ l ((map_at p.1 y).symm ▸ e)).elim
  obtain ⟨H,f⟩ := h.tape v nw (word p).1.1
  obtain ⟨R,f'⟩ := h.tape v nw (word q).1.1
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨_,_,_,_,_,_,t,read⟩ := sharp_actual_em_literal_frame_rows G X B
  obtain ⟨_,_,l⟩ := g.begin o G t d (o.2.1 _ w _ r _ a) nw p q
  obtain ⟨_,_,j⟩ := l.fold h G t nw (word p).1.1 (word q).1.1 f f'
  exact ((word p).read nw u a o c f).symm.trans ((j.mark G read).trans ((word q).read nw u a o c f'))

end IU13B2.Dyadic.InternalTree.Loom
