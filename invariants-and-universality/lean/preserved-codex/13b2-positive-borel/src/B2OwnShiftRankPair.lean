import B2OwnShiftSeparate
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


theorem shiftClosed.pair (c : shiftClosed V i) (o : V.Ordinal κ) (w : V.mem V.omega i)
    (u : V.mem i κ) (v : levels V κ H) (a : V.mem x (V.app H i)) (b : V.mem y (V.app H i)) :
    V.mem (V.pair x y) (V.app H i) := by
  obtain ⟨p,d,f⟩ := c.nextRank o w u v a
  obtain ⟨q,e,g⟩ := c.nextRank o w u v b
  have l (r) (h : V.mem r i) (s : V.mem x (V.app H r)) (t : V.mem y (V.app H r)) :
      V.mem (V.pair x y) (V.app H i) := by
    refine (v.2 _ (below_top u) _).mpr ⟨r,h,?_⟩
    intro z j
    rcases (V.laws.pair_spec _ _ _).mp j with rfl|rfl
    · exact s
    exact t
  rcases (ord_mem o u).2.2 _ _ d e with z|z|z
  · exact l _ e (z ▸ f) g
  · exact l _ e (v.mono o (below_top (o.1 _ u _ e)) z _ f) g
  exact l _ d f (v.mono o (below_top (o.1 _ u _ d)) z _ g)

theorem shiftClosed.ordered (c : shiftClosed V i) (o : V.Ordinal κ) (w : V.mem V.omega i)
    (u : V.mem i κ) (v : levels V κ H) (a : V.mem x (V.app H i)) (b : V.mem y (V.app H i)) :
    V.mem (V.ordered x y) (V.app H i) :=
  c.pair o w u v (c.pair o w u v a a) (c.pair o w u v a b)

theorem orderedBlock.start (r : orderedBlock V V.omegaOne J f)
    (u : V.sub J κ) (o : V.Ordinal κ) :
    ∃ i, V.mem i J ∧ ∀ n z, risingTuple V n J z → markedTuple V J i n z := by
  have w := V.laws.omegaOne_spec
  have a := w.1.1.1 _ w.2.1 _ V.laws.infinity.1.1
  have b := (r.1.2 _ a).1
  refine ⟨_,b,fun _ _ t => ⟨t.1,?_,t.2⟩⟩
  intro k d h
  obtain ⟨l,p,e⟩ := r.2.1 _ (t.1.2 _ d).1
  rw [← e] at h
  rcases w.1.1.2.2 _ _ a p with c|c|c
  · rw [c] at h
    exact not_self h
  · exact not_self (o.2.1 _ (u _ b) _ h _ (r.2.2 _ _ a p c))
  exact V.laws.empty_spec _ c

end IU13B2.Dyadic.InternalTree.Loom
