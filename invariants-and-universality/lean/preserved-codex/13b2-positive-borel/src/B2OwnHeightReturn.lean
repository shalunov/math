import B2OwnHeightTest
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


def returnsBelow (V : ZFCModel.{0}) (J A : V.obj) :=
  ∀ i, V.mem i J → ∀ n, V.mem n V.omega → ∀ f, V.mem f A →
    ∀ z Z P a, risingTuple V n J z → risingTuple V n J Z →
      frontPiece V z i P → frontPiece V Z i P → V.mem a i → V.atPair f z a → V.atPair f Z a

theorem returnSlot.returns (o : V.Ordinal κ) (v : levels V κ H) (u : V.sub J κ)
    (h : ∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i)
    (r : V.Map e A β) (j : V.InjOn e A) (d : V.Product V.omega κ Q)
    (s : V.Rel (V.app H κ) (V.power Q) D (returnSlot V A e)) (t : rankAgreement V H D J) :
    returnsBelow V J A := by
  intro i l n w f k z Z P a b b' p p' c y
  obtain ⟨Y,m,q,a₀,m₀,c₀,f₀⟩ := laterSlot.enumerate w P
  obtain ⟨x,d₁,g⟩ := p.split a₀ c₀ f₀ b
  obtain ⟨x',d₂,g'⟩ := p'.split a₀ c₀ f₀ b'
  obtain ⟨β₀,o₀,e₀⟩ := h _ l
  have ik := u _ l
  have i₀ := v.ordinals o (below_top ik)
  have e₁ := i₀ _ (o.2.1 _ ik _ β₀ _ (r.2 _ k).1)
  have p₀ := p.bounded b.1 w e₀ o o₀ ik v
  have q₀ : V.mem q (V.app H i) := by
    refine e₀.finite o o₀ ik v (finite_map m₀ c₀.1) ?_
    intro x z'
    obtain ⟨k₀,t₁,rfl⟩ := c₀.1.1 _ z'
    have g₀ := (a₀ _).mp (c₀.1.2 _ t₁).1
    exact e₀.ordered o o₀ ik v (i₀ _ (o.2.1 _ ik _ o₀ _ (V.omega_ord.1 _ m₀ _ t₁)))
      (i₀ _ (o.2.1 _ ik _ o₀ _ (V.omega_ord.1 _ w _ g₀.1)))
  have key : V.mem (returnKey V (V.app e f) a P q) (V.app H i) :=
    e₀.ordered o o₀ ik v e₁ (e₀.ordered o o₀ ik v (i₀ _ c) (e₀.ordered o o₀ ik v p₀ q₀))
  have kb := v.mono o (at_top _ _) ik _ key
  have bound x (a : markedTuple V J i m x) :=
    finiteWord.bound d m₀ ((show risingTuple V m J x from ⟨a.1,a.2.2⟩).widen u).1
  have agree := t i l _ key m m₀ x x' d₁ d₂
  rw [s.2 _ _ kb (bound _ d₁),s.2 _ _ kb (bound _ d₂),
    returnSlot.read r j k g,returnSlot.read r j k g'] at agree
  exact agree.mp y

end IU13B2.Dyadic.InternalTree.Loom
