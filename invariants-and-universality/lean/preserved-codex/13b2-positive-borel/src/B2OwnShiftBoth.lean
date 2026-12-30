import B2OwnShiftDuplex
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


theorem omegaOneGood.both (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.Map f κ κ) (b : V.mem β κ) (D E : V.obj) :
    ∃ J g, V.sub J κ ∧ orderedBlock V V.omegaOne J g ∧
      (∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      rankAgreement V H D J ∧ rankAgreement V H E J := by
  obtain ⟨P,r⟩ := V.cartesian V.omega κ
  obtain ⟨T,c⟩ := twoTests.build V D E (V.app H κ) (V.power P)
  obtain ⟨J,g,u,l,a,w⟩ := p.rank_regressive h v m b T
  have d : V.empty ≠ V.succ V.empty := fun z => not_self (z ▸ at_top V V.empty :
    V.mem (V.succ V.empty) (V.succ V.empty))
  have lift (k) (t : V.mem k V.omega) (R : V.obj)
      (e : ∀ x z, twoTests V D E V.empty (V.succ V.empty) (V.ordered k x) z ↔ V.atPair R x z) :
      rankAgreement V H R J := by
    intro i y x b n r₀ z Z q s
    have o := h.1.1
    obtain ⟨_,j,cl,_⟩ := a _ y
    have x' := cl.ordered o j (u _ y) v
      (v.ordinals o (below_top (u _ y)) _ (o.2.1 _ (u _ y) _ j _ t)) b
    have x'' := v.mono o (at_top _ _) (u _ y) _ x'
    have y' (z) (q : markedTuple V J i n z) :=
      (c.2 _ _ x'' (finiteWord.bound r r₀ ((show risingTuple V n J z from
        ⟨q.1,q.2.2⟩).widen u).1)).trans (e x z)
    exact (y' _ q).symm.trans ((w i y _ x' _ r₀ _ _ q s).trans (y' _ s))
  exact ⟨J,g,u,l,a,lift _ V.laws.infinity.1.1 D (fun _ _ => twoTests.first d),
    lift _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1) E (fun _ _ => twoTests.second d)⟩

end IU13B2.Dyadic.InternalTree.Loom
