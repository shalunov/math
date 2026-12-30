import B2ShiftCancel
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

/-- Evaluate every partial representative in its own long target.
    This chart is local to a single ultrapower. -/
structure rawFactor (a : localMove V δ W H κ ℓ θ R Y j A) (h : V.obj) : Prop where
  el : Elementary V a.T (V.app j A) h
  eval : ∀ g s, V.mem (V.ordered g s) a.W₀ →
    V.app h (V.app a.q (V.ordered g s)) = V.app (V.app j g) s
  square : ∀ x, V.mem x A → V.app h (V.app a.f x) = V.app j x

theorem localMove.raw (a : localMove V δ W H κ ℓ θ R Y j A) :
    ∃ h, rawFactor a h := by
  have u := a.issuer
  obtain ⟨_,_,D,_,_,_,_,_,S',_,_,o,c⟩ := actual_aligned_chosen u
    a.before a.after a.step.1 a.edge
  obtain ⟨h,e,ev,sq⟩ := issuer_values u o c
  refine ⟨h,e,?_,sq⟩
  intro g s rep
  obtain ⟨_,_,_,_,_,_,gg,read,hit,eq⟩ := (a.edge.reps _).mp rep
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [← map_at c.table read] at hit
  obtain ⟨si,g',m',e'⟩ := c.represented _ _ rep
  obtain ⟨rep',val⟩ := c.scalar _ si _ m'
  have same := e'.trans val.symm
  have accepted := ((c.read₁ _ _ gg.1).mp hit).2
  have coord := o.seeds.coordinates
  have full : PartialFunctionOn V a.K A g' (V.app D s) :=
    ⟨fun _ z => (a.edge.tuples _).mpr ⟨_,(coord.lengths.2 _ si).1,
      (coord.stock _ si _).mp z⟩,LevyGraph.of_map (((o.diagrams.rows _ si).2.stock _).mp m')⟩
  rw [same,ev _ si _ m']
  exact (actual_selected_binary u.h u.v u.el (u.r.trans u.θo (at_top _ _)) u.ty
    (issuer_below u) c.domain u.ax c.sourcePairs c.targetPairs c.table₂ c.read₂
    si si full gg (o.sections _ si).1 accepted true).mp ((c.atomic _ _ rep' rep true).mpr same.symm)

end IU13B2.Dyadic.InternalTree.Loom
