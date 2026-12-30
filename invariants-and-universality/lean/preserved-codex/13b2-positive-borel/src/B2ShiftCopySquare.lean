import B2ShiftPairEvaluate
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

/-- One actual instance of the copy equations of Neeman, Diagram 3.
    The copied object b carries its own short tables and quotient. -/
structure splitCopy (a : localMove V δ W H κ ℓ θ R Y j A)
    (b : localMove V δ W H κ ℓ θ R Y j B) (π σ τ : V.obj) : Prop where
  elementary : Elementary V a.T b.T τ
  square : ∀ x, V.mem x A → V.app τ (V.app a.f x) = V.app b.f (V.app π x)
  reps : ∀ g s, V.mem (V.ordered g s) a.W₀ →
    V.mem g A ∧ V.mem s a.I ∧
    V.mem (V.ordered (V.app π g) (V.app σ s)) b.W₀ ∧
    V.app τ (V.app a.q (V.ordered g s)) = V.app b.q (V.ordered (V.app π g) (V.app σ s))
  factors : ∃ i k, rawFactor a i ∧ rawFactor b k ∧
    Elementary V (V.app j A) (V.app j B) (V.app j π) ∧
    ∀ y, V.mem y a.T → V.app k (V.app τ y) = V.app (V.app j π) (V.app i y)

theorem pairInput.copy {a : localMove V δ W H κ ℓ θ R Y j A}
    (p : pairInput a B π σ) (b : localMove V δ W H κ ℓ θ R Y j B) :
    ∃ τ, splitCopy a b π σ τ := by
  obtain ⟨i,old⟩ := a.raw
  obtain ⟨k,new⟩ := b.raw
  have u := a.issuer
  have tr := u.r.trans u.θo (at_top _ _)
  have ij := shiftGraphImage u.h u.v u.el tr u.ty (issuer_below u) u.ax b.issuer.ax
    u.a0 p.pre
  obtain ⟨h,el,sq⟩ := actual_elementary_composition old.el ij
  have rep g s (gs : V.mem (V.ordered g s) a.W₀) :
      V.mem g A ∧ V.mem s a.I ∧ V.mem (V.ordered (V.app π g) (V.app σ s)) b.W₀ ∧
      V.app h (V.app a.q (V.ordered g s)) =
        V.app k (V.app b.q (V.ordered (V.app π g) (V.app σ s))) := by
    obtain ⟨g₁,s₁,r,t⟩ := p.evaluate b g s gs
    refine ⟨g₁,s₁,r,?_⟩
    rw [sq _ (a.edge.map.2 _ gs).1,old.eval _ _ gs,new.eval _ _ r,t]
  obtain ⟨τ,e,eq⟩ := shiftCancel el new.el (by
    intro y yt
    obtain ⟨w,m,rfl⟩ := a.edge.onto _ yt
    obtain ⟨g,s,_,_,_,_,_,_,_,rfl⟩ := (a.edge.reps _).mp m
    obtain ⟨_,_,z,v⟩ := rep _ _ m
    exact ⟨_,(b.edge.map.2 _ z).1,v⟩)
  refine ⟨τ,e,?_,?_,i,k,old,new,ij,fun y t => (eq y t).symm.trans (sq y t)⟩
  · intro x xa
    have d := (a.step.1.2 _ xa).1
    have b₀ := (p.pre.1.2 _ xa).1
    apply new.el.2.1 _ _ (e.1.2 _ d).1 (b.step.1.2 _ b₀).1
    rw [← eq _ d,sq _ d,old.square _ xa,new.square _ b₀]
    have l := issuer_below u _ (rank_map_mem u.h u.v u.ax b.issuer.ax p.pre.1)
    exact map_at ij.1 (elementary_atPair_image u.el tr u.ty l
      (tr _ (issuer_below u _ u.ax) _ xa) (tr _ (issuer_below u _ b.issuer.ax) _ b₀)
      (p.pre.1.2 _ xa).2)
  intro g s gs
  obtain ⟨gm,sm,z,v⟩ := rep _ _ gs
  have d := (a.edge.map.2 _ gs).1
  exact ⟨gm,sm,z,new.el.2.1 _ _ (e.1.2 _ d).1 (b.edge.map.2 _ z).1
    ((eq _ d).symm.trans v)⟩

end IU13B2.Dyadic.InternalTree.Loom
