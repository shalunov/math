import B2FullMarkCombine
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


def belowCriticalClosed (V : ZFCModel.{0}) (κ T : V.obj) :=
  ∀ D, V.mem D κ → ∀ y, V.Map y D T → V.mem y T

theorem localMove.sequenceClosed (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (c : exactStrength V δ W ℓ r.T) : belowCriticalClosed V κ r.T := by
  obtain ⟨l,d,t,_⟩ := c
  have u := r.issuer
  obtain ⟨L,w⟩ := u.v.restrict u.h.1.1 d
  have y := u.v.agree w u.h.1.1 (below_top d) (at_top _ _)
  rw [y] at t
  have o := w.ordinals l.1.1 (at_top _ _)
  have a : V.sub r.I (V.app L ℓ) := by
    intro x b
    obtain ⟨n,p,m⟩ := ((r.edge.labels _).mp b).1
    exact (innerGround.rank l w).lists.tuple p (fixedMapUp o m.map)
  intro D p y b
  obtain ⟨g,s,m,w',z⟩ := r.chooseRows v h e k b
  have q := o _ (l.1.1.1 _ u.kell _ p)
  have f : V.Map s D (V.app L ℓ) := fixedMapUp a w'
  have t₀ := returnClosed.rank l w q (V.pair s D)
  have sm := t₀ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) (fun _ z => z) _
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) f
  exact r.combineRows v h e k p b m w' (t _ sm) z

theorem localMove.countablyClosed (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (c : exactStrength V δ W ℓ r.T) :
    ∀ y, V.Map y V.omega r.T → V.mem y r.T :=
  r.sequenceClosed v h e k c _ r.issuer.ωκ

end IU13B2.Dyadic.InternalTree.Loom
