import B2ShiftPairData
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

/-- The equality of values is in the target of the copied
    ultrapower's own long factor. The two successor targets may differ. -/
theorem pairInput.evaluate {a : localMove V δ W H κ ℓ θ R Y j A}
    (p : pairInput a B π σ) (b : localMove V δ W H κ ℓ θ R Y j B)
    (g s : V.obj) (gs : V.mem (V.ordered g s) a.W₀) :
    V.mem g A ∧ V.mem s a.I ∧ V.mem (V.ordered (V.app π g) (V.app σ s)) b.W₀ ∧
    V.app (V.app j π) (V.app (V.app j g) s) =
      V.app (V.app j (V.app π g)) (V.app σ s) := by
  obtain ⟨_,_,C,U,_,si,h,r,m,eq⟩ := (a.edge.reps _).mp gs
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  have ga := p.functions _ _ h.1 h.2.map
  obtain ⟨ca,fix,pt⟩ := p.low _ h.1
  obtain ⟨map,pull⟩ := liftPartial p.pre a.before p.target h.2.map ga ca fix pt
  obtain ⟨ii,kk,ee,_⟩ := a.sameExtender b
  have fun₁ : PartialFunctionOn V b.K B (V.app π g) C :=
    ⟨kk.symm ▸ h.1,LevyGraph.of_map map⟩
  rw [p.labels _ si]
  refine ⟨ga,si,(b.edge.reps _).mpr ⟨_,_,_,U,(b.edge.partials _).mpr ⟨C,fun₁⟩,
    ii.symm ▸ si,fun₁,ee.symm ▸ r,m,rfl⟩,?_⟩
  have u := a.issuer
  have tr := u.r.trans u.θo (at_top _ _)
  have ax := issuer_below u _ u.ax
  have bx := issuer_below u _ b.issuer.ax
  have cx := tr _ ax _ ca
  have gx := tr _ ax _ ga
  have px := issuer_below u _ (rank_map_mem u.h u.v u.ax b.issuer.ax p.pre.1)
  have mx := tr _ bx _ (p.pre.1.2 _ ga).1
  have v := elementary_bounded_seed_pull_image u.el tr u.ty gx px mx pull
  have l := elementary_literal_map_image u.el tr u.ty cx ax gx h.2.map
  have z := elementary_literal_map_image u.el tr u.ty ax bx px p.pre.1
  have y := elementary_literal_map_image u.el tr u.ty cx bx mx map
  rw [← map_at a.edge.table r] at m
  exact (seed_pull_function_read l z y v ((a.edge.read₁ _ _ h.1).mp m).2).symm

end IU13B2.Dyadic.InternalTree.Loom
