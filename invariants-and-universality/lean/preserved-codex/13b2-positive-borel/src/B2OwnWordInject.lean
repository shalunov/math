import B2OwnWordPeel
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


theorem digitWord.align (p : digitWord V κ γ n z) (q : digitWord V κ γ m Z)
    (d : V.mem x γ) (e : V.mem y γ) (o : V.Ordinal κ)
    (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (h : indexTape V κ V.empty x n z H) (g : indexTape V κ V.empty y m Z F) :
    ∀ i, V.mem i V.omega → ∀ j k, V.atPair H i k → V.atPair F j k →
      x = y ∧ i = j ∧ ∀ t, V.mem t i → ∀ a b, V.atPair z t a → V.atPair Z t b → a = b := by
  refine V.induct (push H (push F (push x (push y (push z (V.env Z)))))) (fun s =>
    ∀ j k, V.atPair (s 1) (s 0) k → V.atPair (s 2) j k → s 3 = s 4 ∧ s 0 = j ∧
      ∀ t, V.mem t (s 0) → ∀ a b, V.atPair (s 5) t a → V.atPair (s 6) t b → a = b)
    (by sets16410) ?_ ?_
  · intro j k u v
    change V.atPair H V.empty k at u
    change V.atPair F j k at v
    have a := (map_at h.map h.2.1).symm.trans (map_at h.map u)
    have b := (pair_domain g.map v).1
    rcases omega_split (V.omega_ord.1 _ (V.laws.infinity.1.2 _ mw) _ b) with rfl|⟨r,w,rfl⟩
    · exact ⟨a.trans ((map_at g.map v).symm.trans (map_at g.map g.2.1)),rfl,
        fun _ z => (V.laws.empty_spec _ z).elim⟩
    have l := (ord_mem V.omega_ord (V.laws.infinity.1.2 _ mw)).1 _ b _ (at_top _ _)
    have t := ((V.mem_succ _ _).mp l).resolve_right
      (fun u => not_self ((show V.mem (V.succ m) (V.succ m) by rwa [u] at b)))
    have f := q.positive mw g t
    rw [map_at g.map v,← a] at f
    exact (not_self ((ord_mem o (pair_domain h.map h.2.1).2).1 _ f _ d)).elim
  intro i iw ih j k u v
  change V.atPair H (V.succ i) k at u
  change V.atPair F j k at v
  have pred {i n} (w : V.mem n V.omega) (v : V.mem (V.succ i) (V.succ n)) : V.mem i n := by
    rcases (V.mem_succ _ _).mp v with d|rfl
    · exact (ord_mem V.omega_ord w).1 _ d _ (at_top _ _)
    exact at_top _ _
  have r := pred nw (pair_domain h.map u).1
  have l := (pair_domain g.map v).1
  have k' := (map_at h.map u).trans (map_at g.map v).symm
  rcases omega_split (V.omega_ord.1 _ (V.laws.infinity.1.2 _ mw) _ l) with rfl|⟨j,jw,rfl⟩
  · have t := p.positive nw h r
    rw [k',map_at g.map g.2.1] at t
    exact (not_self ((ord_mem o (pair_domain g.map g.2.1).2).1 _ t _ e)).elim
  have t := pred mw l
  obtain ⟨c,b⟩ := p.peel q d e o nw mw h g r t k'
  obtain ⟨a,rfl,w⟩ := ih j _ (h.map.2 _ (below_top r)).2 (b.symm ▸ (g.map.2 _ (below_top t)).2)
  refine ⟨a,rfl,?_⟩
  intro l v
  rcases (V.mem_succ _ _).mp v with u|rfl
  · exact w _ u
  intro a b l r
  exact (map_at p.1.1 l).symm.trans (c.trans (map_at q.1.1 r))

end IU13B2.Dyadic.InternalTree.Loom
