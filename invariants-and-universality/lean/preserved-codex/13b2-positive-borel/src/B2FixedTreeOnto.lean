import B2FixedTreeRep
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

/-- A representative for any point in the image cut may have values
    outside the cut. Restrict its domain to the actual preimage. Its
    original label still witnesses acceptance and its quotient is unchanged. -/
theorem fixedReps.onto (c : fixedReps a₁ Q G₁ W₁)
    (r : rawFactor a₁ i) (w : V.mem y (V.app a₁.f Q)) :
    ∃ p, V.mem p W₁ ∧ y = V.app a₁.q p := by
  have h := a₁.issuer
  have tr := h.r.trans h.θo (at_top _ _)
  have sub := issuer_below h
  have k := (a₁.step.1.2 _ c.part).1
  have b := a₁.after _ k _ w
  have inside := (r.el.mem_iff b k).mpr w
  rw [r.square _ c.part] at inside
  obtain ⟨p,v,rfl⟩ := a₁.edge.onto _ b
  obtain ⟨g,s,D,B,_,si,u,p',m,rfl⟩ := (a₁.edge.reps _).mp v
  rw [r.eval _ _ v] at inside
  rw [← map_at a₁.edge.table p'] at m
  have z := ((a₁.edge.read₁ _ _ u.1).mp m).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,stock⟩ :=
    actual_aligned_chosen h a₁.before a₁.after a₁.step.1 a₁.edge
  have d := rank_subset_mem h.v stock.domain u.1
  have q := h.v.trans h.h.1.1 (at_top _ _) _ h.ax _ c.part
  have gm := u.2.map
  have gx := sub _ (rank_map_mem h.h h.v d h.ax gm)
  have jg := elementary_literal_map_image h.el tr h.ty (sub _ d) (sub _ h.ax) gx gm
  obtain ⟨C,f,s₁,pre,mf,hf⟩ := fixedFiber.cut gm Q
  have cv := rank_subset_mem h.v d s₁
  have cx := sub _ cv
  have hit := ((pre.image h.el tr h.ty (sub _ d) gx (sub _ q) cx) _ z).mpr
    ⟨_,inside,(jg.2 _ z).2⟩
  have p₁ : PartialFunctionOn V a₁.K Q f C :=
    ⟨fun _ t => u.1 _ (s₁ _ t),LevyGraph.of_map mf⟩
  have valid : V.mem (V.ordered f s) W₁ :=
    (c.reps _).mpr ⟨_,_,_,_,(c.graphs _).mpr ⟨_,p₁⟩,si,p₁,
      (a₁.edge.table.2 _ ((V.laws.power_spec _ _).mpr p₁.1)).2,
      (a₁.edge.read₁ _ _ p₁.1).mpr ⟨si,hit⟩,rfl⟩
  have t := c.sub _ valid
  refine ⟨_,valid,r.el.2.1 _ _ b (a₁.edge.map.2 _ t).1 ?_⟩
  rw [r.eval _ _ v,r.eval _ _ t]
  exact (elementary_seed_restrict h.el tr h.ty (sub _ d) (sub _ h.ax) cx gx
    (sub _ (rank_map_mem h.h h.v cv q mf)) gm (fixedMapUp (a₁.before _ c.part) mf)
    s₁ hf _ hit).symm

end IU13B2.Dyadic.InternalTree.Loom
