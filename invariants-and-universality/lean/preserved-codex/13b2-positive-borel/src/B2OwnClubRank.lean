import B2OwnClubEncode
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


def rankAgreement (V : ZFCModel.{0}) (H D J : V.obj) :=
  ∀ i, V.mem i J → ∀ x, V.mem x (V.app H i) →
    ∀ n, V.mem n V.omega → ∀ z Z, markedTuple V J i n z → markedTuple V J i n Z →
      (V.atPair D x z ↔ V.atPair D x Z)

theorem omegaOneGood.rank_regressive (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.Map f κ κ) (b : V.mem β κ) (D : V.obj) :
    ∃ J g, V.sub J κ ∧ orderedBlock V V.omegaOne J g ∧
      (∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      rankAgreement V H D J := by
  obtain ⟨e,u,a,t⟩ := p.slots h v
  obtain ⟨r,d,l⟩ := p.slot_bound h v u m b
  obtain ⟨E,c⟩ := encodeFirstSlot u a D
  obtain ⟨J,g,s,q,w,y⟩ := p.regressive h d E
  have o := h.1.1
  have z (i) (j : V.mem i J) (x) (k : V.mem x i) :
      V.mem (V.app r x) i :=
    (w i j).2.2 _ k _ (d.2 _ (o.1 _ (s _ j) _ k)).2
  refine ⟨J,g,s,q,?_,?_⟩
  · intro i j
    have oi := ord_mem o (s _ j)
    obtain ⟨b',e',_⟩ := w i j
    refine ⟨oi.1 _ (z i j _ b') _ (l _ h.2.1).1,b',e',?_⟩
    intro x k a' r'
    rw [← map_at m r']
    exact oi.1 _ (z i j _ k) _ (l _ (o.1 _ (s _ j) _ k)).2.1
  intro i j x k n r₀ Z Z' t₁ t₂
  have ik := s _ j
  have xi := v.mono o (at_top _ _) ik _ k
  obtain ⟨b',e',_⟩ := w i j
  obtain ⟨k',i',y'⟩ := e'.nextRank o b' ik v k
  have l' := (ord_mem o ik).1 _ (z i j _ i') _ ((l _ (o.1 _ ik _ i')).2.2 _ y')
  rw [← c _ xi Z,← c _ xi Z']
  exact y _ j _ l' (t _ xi).1 (t _ xi).2 _ r₀ _ _ t₁ t₂

end IU13B2.Dyadic.InternalTree.Loom
