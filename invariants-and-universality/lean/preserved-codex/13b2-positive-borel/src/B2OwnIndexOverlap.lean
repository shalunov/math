import B2OwnIndexSum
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


theorem shiftGraph.initial (h : shiftGraph V i a y f) (g : shiftGraph V i b Y F)
    (o : V.Ordinal a) (s : V.sub a b) : ∀ z, V.mem z a → V.app f z = V.app F z := by
  obtain ⟨D,d⟩ := V.cut a (push f (V.env F)) (fun t =>
    ∃ u v, V.atPair (t 1) (t 0) u ∧ V.atPair (t 2) (t 0) v ∧ ¬u = v) (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z a ∧ ∃ u v, V.atPair f z u ∧ V.atPair F z v ∧ ¬u = v at d
  have enter (z) (u : V.mem z a) (l : V.app f z ≠ V.app F z) :=
    (d z).mpr ⟨u,_,_,(h.1.2 _ u).2,(g.1.2 _ (s _ u)).2,l⟩
  intro z u
  by_contra bad
  obtain ⟨x,m,w⟩ := V.laws.foundation D (fun e => V.laws.empty_spec _ (e ▸ enter z u bad))
  obtain ⟨xm,p,q,l,r,n⟩ := (d _).mp m
  exact n ((map_at h.1 l).symm.trans (((h.lower xm).copy (g.lower (s _ xm)) h.1 g.1
    (fun _ b => Classical.byContradiction (fun t => w _ b (enter _ (o.1 _ xm _ b) t)))).trans
      (map_at g.1 r)))

theorem shiftGraph.unique (h : shiftGraph V i a y f) (g : shiftGraph V i a Y F)
    (o : V.Ordinal a) : y = Y :=
  h.2.1.copy g.2.1 h.1 g.1 (h.initial g o (fun _ t => t))

theorem shiftGraph.at (h : shiftGraph V i a y f) (g : shiftGraph V i b Y F)
    (o : V.Ordinal b) (s : V.mem a b) : V.app F a = y :=
  (h.2.1.copy (g.lower s) h.1 g.1 (h.initial g (ord_mem o s) (o.1 _ s))).symm

theorem shiftGraph.lt (h : shiftGraph V i a y f) (g : shiftGraph V i b Y F)
    (o : V.Ordinal b) (s : V.mem a b) : V.mem y Y :=
  h.at g o s ▸ (g.1.2 _ s).1

theorem shiftGraph.above (h : shiftGraph V i a y f) : ¬V.mem y i :=
  fun w => not_self (h.2.1.1 _ w)

end IU13B2.Dyadic.InternalTree.Loom
