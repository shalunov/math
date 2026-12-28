import WeftShortMount
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}

/-- The same graph is read both from literal first-coordinate assignments
and from the series of finite stems in this extension. -/
theorem root_series (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ W : Stock (s.world g), ∃ z : Generic (tripleOrder W) (s.active g W),
      ∃ j : Inclusion (Ext (factor_first z)) E, ∃ r v H,
        FromStems j (secondFilter z) r ∧ RealizedSeries E (j.j (Dyadic.F (factor_first z))) r v H ∧
        ZeroRule E v ∧ ∀ x y, V.mem x (C V) →
          (rootValue V Q₀ R₀ G x y ↔ E.app v (e.j x) = e.j y) := by
  intro E e
  obtain ⟨j,u,_,p⟩ := segment_inclusion M g s.site (s.before g)
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_,_⟩ := m.evaluated g W
  obtain ⟨z,b⟩ := active_tower s m M g j p W
  obtain ⟨i,k,r,v,H,d,l⟩ := realize_factor z b
  refine ⟨W,z,i,r,v,H,d,l,zero_rule (factor_first z) i k l,?_⟩
  intro x y h
  have step (t) (a : rootValue V Q₀ R₀ G x t) : E.app v (e.j x) = e.j t := by
    have q := (i.graph _ _ _).mpr ((root_union s g W tab z x t).mp a)
    rw [k,k,u,u] at q
    exact map_at l.2.1.1 (l.2.2.2 _ _ q).1
  refine ⟨step y,?_⟩
  intro q
  obtain ⟨t,_,a,_⟩ := root_total s m g h
  have eq := e.inj _ _ ((step t a).symm.trans q)
  exact eq ▸ a

end IU13B2.Dyadic.InternalTree.Loom
