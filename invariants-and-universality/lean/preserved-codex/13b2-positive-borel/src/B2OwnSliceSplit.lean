import B2OwnSliceRoom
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


theorem rankAgreement.split {D E R : V.obj} (o : V.Ordinal κ) (v : levels V κ H)
    (u : V.sub J κ) (g : ∀ i, V.mem i J → V.mem V.omega i ∧ shiftClosed V i)
    (p : V.Product V.omega κ P)
    (c : V.Rel (V.app H κ) (V.power P) R (twoTests V D E V.empty (V.succ V.empty)))
    (w : rankAgreement V H R J) : rankAgreement V H D J ∧ rankAgreement V H E J := by
  have d : V.empty ≠ V.succ V.empty := fun z => not_self (z ▸ at_top V V.empty :
    V.mem (V.succ V.empty) (V.succ V.empty))
  have tag {x n i} (l : V.mem i J) (a : V.mem x (V.app H i)) (b : V.mem n V.omega)
      {k} (y : V.mem k V.omega) {z Z} (q : markedTuple V J i n z) (s : markedTuple V J i n Z) :
      twoTests V D E V.empty (V.succ V.empty) (V.ordered k x) z ↔
      twoTests V D E V.empty (V.succ V.empty) (V.ordered k x) Z := by
    obtain ⟨m,r⟩ := g i l
    have bound := r.ordered o m (u _ l) v
      (v.ordinals o (below_top (u _ l)) _ (o.2.1 _ (u _ l) _ m _ y)) a
    have high := v.mono o (at_top _ _) (u _ l) _ bound
    have f (t) (j : markedTuple V J i n t) := c.2 _ _ high
      (finiteWord.bound p b ((show risingTuple V n J t from ⟨j.1,j.2.2⟩).widen u).1)
    exact (f _ q).symm.trans ((w _ l _ bound _ b _ _ q s).trans (f _ s))
  constructor
  · intro i l x a n b z Z q s
    exact (twoTests.first d).symm.trans
      ((tag l a b V.laws.infinity.1.1 q s).trans (twoTests.first d))
  intro i l x a n b z Z q s
  exact (twoTests.second d).symm.trans
    ((tag l a b (V.laws.infinity.1.2 _ V.laws.infinity.1.1) q s).trans (twoTests.second d))

end IU13B2.Dyadic.InternalTree.Loom
