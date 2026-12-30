import B2FixedTreeLower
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

theorem fixedHeight (h : Inaccessible V κ) (v : levels V κ H)
    (d : V.mem D (V.app H κ)) (o : V.Ordinal α)
    (m : V.Map f D α) (a : V.Onto f D α) : V.mem α (V.app H κ) := by
  have k := h.1.1
  apply v.ordinals k (at_top _ _)
  rcases V.ord_compare o k with u|u
  · obtain ⟨p,w⟩ := V.relate κ D (V.env f)
      (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
    change V.Rel κ D p (fun x y => V.atPair f y x) at w
    obtain ⟨g,l,r⟩ := select w (by
      intro x s
      obtain ⟨i,iw,eq⟩ := a x (u _ s)
      exact ⟨i,iw,eq ▸ (m.2 _ iw).2⟩)
    have z : V.AtMost κ D := by
      refine ⟨g,l,?_⟩
      intro i j t b eq
      rw [← map_at m (r _ t),← map_at m (r _ b),eq]
    obtain ⟨b,t,s⟩ := rank_member_small h v d
    exact (V.smaller h.1 t (V.trans z s)).elim
  exact u

theorem fixedCleanOrder (h : Inaccessible V κ) (v : levels V κ H)
    (d : V.mem D (V.app H κ)) (Z : V.obj) :
    ∃ Z', V.mem Z' (V.app H κ) ∧ V.Rel D D Z' (V.atPair Z) := by
  obtain ⟨A,a⟩ := V.relate D D (V.env Z)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel D D A (V.atPair Z) at a
  refine ⟨_,rank_subset_mem v (rank_power_mem h v (rank_power_mem h v d)) ?_,a⟩
  intro t p
  obtain ⟨x,y,u,w,rfl⟩ := a.1 _ p
  have b {D : V.obj} i j (s : V.mem i D) (r : V.mem j D) : V.mem (V.pair i j) (V.power D) := by
    apply (V.laws.power_spec _ _).mpr
    intro x q
    rcases (V.laws.pair_spec _ _ _).mp q with rfl|rfl
    · exact s
    exact r
  exact b _ _ (b _ _ u u) (b _ _ u w)

structure fixedMeasure (V : ZFCModel.{0}) (X D Z θ r : V.obj) : Prop where
  nodes : V.mem D X
  relation : V.mem Z X
  height : V.mem θ X
  graph : V.mem r X
  ordinal : V.Ordinal θ
  rank : V.Map r D θ
  order : fixedOrder V D Z
  down : fixedDecrease V Z r

theorem fixedMeasure.shift (u : fixedMeasure V X D Z θ r) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) :
    fixedMeasure V Y (V.app j D) (V.app j Z) (V.app j θ) (V.app j r) :=
  ⟨(e.1.2 _ u.nodes).1,(e.1.2 _ u.relation).1,(e.1.2 _ u.height).1,(e.1.2 _ u.graph).1,
   e.map_ordinal b u.height u.ordinal,
   elementary_literal_map_image e a b u.nodes u.height u.graph u.rank,
   u.order.image e a b u.nodes u.relation,u.down.image e a b u.relation u.graph⟩

end IU13B2.Dyadic.InternalTree.Loom
