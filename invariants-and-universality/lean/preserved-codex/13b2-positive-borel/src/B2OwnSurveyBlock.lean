import B2OwnSurveyLevel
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


structure surveyed (V : ZFCModel.{0}) (κ H β B X : V.obj)
    (s : Nat → V.obj) (J : V.obj) : Prop where
  card : Inaccessible V κ
  ranks : levels V κ H
  within : V.sub X (V.app H κ)
  low : V.mem (s 0) (V.app H β)
  above : ∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i
  sub : V.sub J κ
  bank : ∃ K R D, surveyBank V κ H X s K R D ∧ rankAgreement V H D J

theorem surveyed.code (p : surveyed V κ H β B X s J) (w : V.mem i J)
    (q : V.mem c (s 0)) : V.mem c (V.app H i) :=
  p.ranks.trans p.card.1.1 (below_top (p.sub _ w)) _
    (p.ranks.mono p.card.1.1 (below_top (p.sub _ w)) (p.above _ w).1 _ p.low) _ q

theorem surveyed.vertical (p : surveyed V κ H β B X s J)
    (w : V.mem i J) (y : V.mem j J) (r : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) i U) (e : V.mem V.empty U)
    (q : V.mem c (s 0)) (n : V.mem m V.omega) (h : V.Map a V.omega U)
    (a₀ : V.mem a X) (d : paddedMap V m a) :
    roomAnswer V X s i c a ↔ roomAnswer V X s j c a := by
  have o := p.card.1.1
  have t := marked_level_rank o p.ranks (p.sub _ w) l
  obtain ⟨_,_,_,b,k⟩ := p.bank
  obtain ⟨_,ω,z⟩ := p.above _ w
  have g : markedTuple V J i V.empty V.empty :=
    ⟨blankWord _ _,fun _ u => (V.laws.empty_spec _ u).elim,fun _ _ u => (V.laws.empty_spec _ u).elim⟩
  exact b.compare p.card p.ranks p.sub w z ω t e (p.code w q) k n V.laws.infinity.1.1
    g g w y (no_self_at _) (fun m => no_self_at _ ((ord_mem o (p.sub _ y)).1 _ r _ m))
    (fun _ u => (V.laws.empty_spec _ u).elim) (fun _ u => (V.laws.empty_spec _ u).elim)
    h h (p.within _ a₀) (p.within _ a₀) d d
    fun _ u => .inl ⟨rfl,(h.2 _ (V.omega_ord.1 _ n _ u)).1⟩

end IU13B2.Dyadic.InternalTree.Loom
