import B2OwnClubUnion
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


theorem shiftGraph.monotone (h : shiftGraph V i a y f) (g : shiftGraph V j b Y F)
    (ko : V.Ordinal κ) (u : V.mem y κ) (v : V.mem Y κ)
    (o : V.Ordinal a) (d : V.sub i j) (e : V.sub a b) : V.sub y Y := by
  obtain ⟨D,r⟩ := V.cut a (push f (V.env F)) (fun s =>
    ∃ x z, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) z ∧ ¬V.sub x z) (by sets16410)
  change ∀ t, V.mem t D ↔ V.mem t a ∧ ∃ x z, V.atPair f t x ∧ V.atPair F t z ∧ ¬V.sub x z at r
  have enter (k) (w : V.mem k a) (u : ¬V.sub (V.app f k) (V.app F k)) :=
    (r k).mpr ⟨w,_,_,(h.1.2 _ w).2,(g.1.2 _ (e _ w)).2,u⟩
  have inf {x z t} (q : V.mem x κ) (s : V.sub x z) (b : V.mem t κ) (a : V.mem z t) : V.mem x t :=
    (V.ord_compare (ord_mem ko q) (ord_mem ko b)).resolve_left (fun n => not_self (s _ (n _ a)))
  have u₀ := u
  have v₀ := v
  have le (k) (w : V.mem k a) : V.sub (V.app f k) (V.app F k) := by
    by_contra bad
    obtain ⟨t,u,l⟩ := V.laws.foundation D (fun eq => V.laws.empty_spec _ (eq ▸ enter _ w bad))
    obtain ⟨v,x,z,c,s,p⟩ := (r _).mp u
    rw [← map_at h.1 c,← map_at g.1 s] at p
    apply p
    intro q n
    rcases (h.lower v).2.2 _ n with m|⟨w,m,b⟩
    · exact (g.lower (e _ v)).1 _ (d _ m)
    have y := o.1 _ v _ m
    have z : V.sub (V.app f w) (V.app F w) :=
      Classical.byContradiction (fun no => l _ m (enter _ y no))
    obtain ⟨x,a,u⟩ := (g.lower (e _ v)).2.1 _ m
    rw [← map_at g.1 u] at a
    rw [← map_at h.1 b]
    exact inf (ko.1 _ u₀ _ (h.1.2 _ y).1) z (ko.1 _ v₀ _ (g.1.2 _ (e _ v)).1) a
  intro x t
  rcases h.2.1.2.2 _ t with p|⟨k,w,u⟩
  · exact g.2.1.1 _ (d _ p)
  rw [← map_at h.1 u]
  exact inf (ko.1 _ u₀ _ (h.1.2 _ w).1) (le _ w) v (g.1.2 _ (e _ w)).1

end IU13B2.Dyadic.InternalTree.Loom
