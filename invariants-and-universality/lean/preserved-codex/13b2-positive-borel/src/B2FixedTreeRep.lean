import B2FixedTreeLocal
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

structure fixedReps (a : localMove V δ W H κ ℓ θ R Y j A) (Q G₁ W₁ : V.obj) : Prop where
  graphs : ∀ f, V.mem f G₁ ↔ ∃ D, PartialFunctionOn V a.K Q f D
  reps : ∀ p, V.mem p W₁ ↔ ShortRepresentative V a.K Q G₁ a.E₁ a.I p
  part : V.mem Q A

theorem fixedReps.sub (c : fixedReps a₁ Q G₁ W₁) : V.sub W₁ a₁.W₀ := by
  intro p w
  obtain ⟨g,s,D,B,_,si,u,t,v,rfl⟩ := (c.reps _).mp w
  have r : PartialFunctionOn V a₁.K A g D :=
    ⟨u.1,LevyGraph.of_map (fixedMapUp (a₁.before _ c.part) u.2.map)⟩
  exact (a₁.edge.reps _).mpr ⟨_,_,_,_,(a₁.edge.partials _).mpr ⟨_,r⟩,si,r,t,v,rfl⟩

theorem fixedReps.lands (c : fixedReps a₁ Q G₁ W₁)
    (r : rawFactor a₁ i) (w : V.mem p W₁) :
    V.mem (V.app a₁.q p) (V.app a₁.f Q) := by
  have h := a₁.issuer
  have x := h.r.trans h.θo (at_top _ _)
  have sub := issuer_below h
  have w' := c.sub _ w
  have b := (a₁.edge.map.2 _ w').1
  apply (r.el.mem_iff b (a₁.step.1.2 _ c.part).1).mp
  obtain ⟨g,s,D,B,_,_,u,t,v,rfl⟩ := (c.reps _).mp w
  rw [r.square _ c.part,r.eval _ _ w']
  rw [← map_at a₁.edge.table t] at v
  have z := ((a₁.edge.read₁ _ _ u.1).mp v).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,k⟩ :=
    actual_aligned_chosen h a₁.before a₁.after a₁.step.1 a₁.edge
  have d := rank_subset_mem h.v k.domain u.1
  have q := h.v.trans h.h.1.1 (at_top _ _) _ h.ax _ c.part
  have m := elementary_literal_map_image h.el x h.ty (sub _ d) (sub _ q)
    (sub _ (rank_map_mem h.h h.v d q u.2.map)) u.2.map
  exact (m.2 _ z).1

end IU13B2.Dyadic.InternalTree.Loom
