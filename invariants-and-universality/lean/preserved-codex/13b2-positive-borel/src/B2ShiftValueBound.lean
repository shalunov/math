import B2ShiftSupport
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

/-- Code the **factor image** of a point below the short critical
    image. This is internal and does not use a second edge. -/
theorem rawFactor.code {a : localMove V δ W H κ ℓ θ R Y j A}
    (z : rawFactor a i) (ka : V.mem κ A)
    (d : V.Product V.omega ℓ U) (p : V.Product a.K κ P)
    (m : V.mem y (V.app a.f κ)) :
    ∃ s C, V.mem s (V.power U) ∧ V.mem C (V.power P) ∧
      V.atPair (V.app j C) s (V.app i y) ∧
      ∀ r, V.atPair (V.app j C) s r → r = V.app i y := by
  have h := a.issuer
  have tr := h.r.trans h.θo (at_top _ _)
  have sub := issuer_below h
  have k := (a.step.1.2 _ ka).1
  have yt := a.after _ k _ m
  have below := (z.el.mem_iff yt k).mpr m
  rw [z.square _ ka] at below
  obtain ⟨w,rep,rfl⟩ := a.edge.onto _ yt
  obtain ⟨g,s,D,_,_,si,gg,u,r,rfl⟩ := (a.edge.reps _).mp rep
  rw [← map_at a.edge.table u] at r
  have hit := ((a.edge.read₁ _ _ gg.1).mp r).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen h a.before a.after a.step.1 a.edge
  have w₀ := rank_subset_mem h.v c.domain gg.1
  have gx := rank_map_mem h.h h.v w₀ h.ax gg.2.map
  have gmap := elementary_literal_map_image h.el tr h.ty (sub _ w₀) (sub _ h.ax)
    (sub _ gx) gg.2.map
  have kv := h.v.ordinals h.h.1.1 (at_top _ _) _ h.kδ
  have pv := column_product h.h h.v c.domain kv p
  obtain ⟨C,read⟩ := V.cut P (V.env g) (fun r => V.mem (r 0) (r 1)) (by sets16410)
  change ∀ x, V.mem x C ↔ V.mem x P ∧ V.mem x g at read
  have cp : V.sub C P := fun _ u => ((read _).mp u).1
  have test := transferIntersection h.el h.ty (sub _ pv) (sub _ gx)
    (sub _ (rank_subset_mem h.v pv cp)) read
  have c₀ := o.seeds.coordinates
  have sk : V.mem s (V.app j a.K) := by
    have law := h.el.transfer3 (((Emb.member V 3 0).imp (Emb.member V 3 1)).all 3)
      (sub _ w₀) (sub _ c.domain) (sub _ w₀)
    exact law.mp (fun x _ => gg.1 x) _ (h.ty _ (h.el.1.2 _ (sub _ w₀)).1 _ hit) hit
  refine ⟨s,C,tuplesBelow d (c₀.labels _ si) (c₀.lengths.2 _ si).1,
    (V.laws.power_spec _ _).mpr cp,(test _).mpr ⟨fullRectangle.image h.el tr h.ty
      (sub _ c.domain) (sub _ kv) (sub _ pv) p sk below,?_⟩,?_⟩
  · rw [z.eval _ _ rep]
    exact (gmap.2 _ hit).2
  intro r₁ mr
  exact (map_at gmap ((test _).mp mr).2).symm.trans (z.eval _ _ rep).symm

end IU13B2.Dyadic.InternalTree.Loom
