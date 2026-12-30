import B2OwnShiftCompare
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


theorem omegaOneGood.words (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.Map f κ κ) (b : V.mem β κ) (s : V.AtMost A β) (E : V.obj) :
    ∃ J g, V.sub J κ ∧ orderedBlock V V.omegaOne J g ∧
      (∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      wordAgreement V κ J W A ∧ rankAgreement V H E J := by
  obtain ⟨e,r,l⟩ := s
  obtain ⟨P,y⟩ := V.cartesian V.omega κ
  obtain ⟨D,c⟩ := wordBit.build V A e (V.app H κ) (V.power P)
  obtain ⟨J,g,u,d,z,w,t⟩ := p.both h v m b D E
  have o := h.1.1
  obtain ⟨i,a,q⟩ := d.start u o
  obtain ⟨b',ω',s',_⟩ := z i a
  have ik := u i a
  have code x (l : V.mem x A) := v.ordinals o (below_top ik) _
    (o.2.1 _ ik _ b' _ (r.2 _ l).1)
  refine ⟨J,g,u,d,z,?_,t⟩
  intro n x x' f f' k j j' l₁ l₂ m₁ m₂
  have pair := s'.ordered o ω' ik v (code _ l₁) (code _ l₂)
  have b₁ (x) (s : risingTuple V n J x) :=
    (c.2 _ _ (v.mono o (at_top _ _) ik _ pair)
      (finiteWord.bound y k (s.widen u).1)).trans (wordBit.read r l l₁ l₂ m₁ m₂ (s.widen u))
  exact (b₁ _ j).symm.trans ((w _ a _ pair _ k _ _ (q _ _ j) (q _ _ j')).trans (b₁ _ j'))

end IU13B2.Dyadic.InternalTree.Loom
