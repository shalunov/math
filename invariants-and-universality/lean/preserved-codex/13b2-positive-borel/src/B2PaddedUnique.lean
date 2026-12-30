import B2PaddedCover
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


def inRound (V : ZFCModel.{0}) (Z J i k : V.obj) :=
  k = V.app Z i ∨ k = V.app J i

theorem roundClock.order (p : roundClock V T Z J)
    (u : V.mem j V.omega) (b : V.mem i j) (a : inRound V Z J i k)
    (c : inRound V Z J j m) : V.mem k m := by
  have l := p.before _ u _ b
  have t : V.mem k (V.app Z j) := by
    rcases a with e|e
    · rw [e]
      rcases p.after (V.omega_ord.1 _ u _ b) with h|h
      · rwa [h]
      exact (ord_mem V.omega_ord (p.base.2 _ u).1).1 _ l _ h
    rwa [e]
  rcases c with e|e
  · rwa [e]
  rw [e]
  rcases p.after u with h|h
  · rwa [← h]
  exact (ord_mem V.omega_ord (p.mark.2 _ u).1).1 _ h _ t

theorem roundClock.unique (p : roundClock V T Z J)
    (u : V.mem i V.omega) (v : V.mem j V.omega)
    (a : inRound V Z J i k) (b : inRound V Z J j k) : i = j := by
  rcases V.omega_ord.2.2 _ _ u v with q|q|q
  · exact q
  · exact (IU16410.not_self V k (p.order v q a b)).elim
  exact (IU16410.not_self V k (p.order u q b a)).elim

theorem roundClock.separate (p : roundClock V T Z J)
    (u : V.mem i V.omega) (v : V.mem i T) : V.app Z i ≠ V.app J i := by
  rw [p.issue _ u v]
  intro h
  apply IU16410.not_self V (V.app Z i)
  conv => rhs; rw [h]
  exact at_top _ _

theorem roundClock.slot (p : roundClock V T Z J) (u : V.mem i V.omega)
    (v : V.mem i T) (j : V.mem k V.omega) : V.app J i ≠ V.app Z k := by
  intro h
  obtain rfl := p.unique u j (.inr rfl) (.inl h)
  exact p.separate u v h.symm

end IU13B2.Dyadic.InternalTree.Loom
