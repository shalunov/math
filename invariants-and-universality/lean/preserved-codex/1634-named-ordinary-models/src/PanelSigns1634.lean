import PanelTask1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

include B v s in
theorem PriorGrid.retains (h : PriorGrid T U K d e r) (t : Coherent T U)
    (k : GView C p d e r) (W : GPanel C) (a : W = T ∨ W = U)
    (m : pair p W.base ∈ P.locked.orderCode) (kb : K ∈ b)
    (u : Paint W.r i x K) (n : Paint W.r i y z) (l : z ∈ K) :
    CrossSign P J i x y K z (Front M i p d e r) (pair K z ∈ T.e ∪ U.e) := by
  obtain ⟨g,f⟩ := h.past B v s t k W a
  have im := (B.unpair (B.transitive W.view.entries.1 u)).1
  have km := B.transitive v.second.1 kb
  have k' := (W.image B s u).2.1
  have z' := (W.image B s n).2.1
  have eq : pair K z ∈ T.e ∪ U.e ↔ pair K z ∈ W.e := by
    rcases a with rfl|rfl
    · exact t.edge k' z'
    exact t.edge_right k' z'
  have move {x y w : ZFSet.{u}} {o : Prop} (sub : w ⊆ K)
      (a : EitherSign P J i x y w (Front M i W.base W.d W.e W.r) o) :
      EitherSign P J i x y w (Front M i p d e r) o := by
    have lift {b' : Bool} (j : EarlySign P J i x y w (Front M i W.base W.d W.e W.r) b') :
        EarlySign P J i x y w (Front M i p d e r) b' :=
      (j.crop B sub km im W.view.dom W.view.edges W.view.graph W.view.entries).monotone m g
        (trunc_mono M i f) k.dom k.edges (trunc_in B im k.entries.1) B
    exact ⟨fun n => lift (a.1 n),fun n => lift (a.2 n)⟩
  constructor
  · intro j
    have r := (W.view.pair_rule B v.second.1 v.third.1 s.raw s.edges u n _ _ rfl).2 _ _ rfl j
    exact (move (fun _ a => v.second.2.1.2.1.1.2.1 _ kb _ l _ a) r.2.2).iff eq
  intro j
  have r := (W.view.pair_rule B v.second.1 v.third.1 s.raw s.edges n u _ _ rfl).2 _ _ rfl j
  exact (move (fun _ a => a) r.2.2).iff (eq.trans W.view.graph.symmetric)

include B v s in
theorem PriorGrid.fixed (h : PriorGrid T U K d e r) (t : Coherent T U)
    (k : GView C p d e r) (m : Overlap T U p) (kb : K ∈ b) (l : z ∈ K)
    (f : FixedEdge T U K z) :
    CanShade P J (Crop M {K} (GPool T U)) K p d e r z (pair K z ∈ T.e ∪ U.e) := by
  intro i x y u n
  have a := pool_support B v T U
  have b := pool_paint.mp ((Paint.crop B a v.second.1).mp u).1
  have d := (b.where_at B s).1
  have z' : z ∈ T.d ∪ U.d := mem_union.mpr (f.imp And.right And.right)
  have g : Painted T U i y z := by
    rcases pool_mark B v T U i d _ z' with h'|⟨w,l'⟩
    · obtain ⟨im,am⟩ := B.unpair (B.transitive a.1 h')
      have r := (h _ z' l).2.2 _ im _ am h' (.inr rfl)
      exact (((k.pair_rule B v.second.1 v.third.1 s.raw s.edges n r) _ _ rfl).1 rfl).elim
    have y' := pool_paint.mp l'
    have e := Stamped.source s.inject ((k.admits B s n).paint).2.2.1 (y'.permit B s m).1
    exact e.symm ▸ y'
  rcases t.together B s b g f with ⟨u,n⟩|⟨u,n⟩
  · exact h.retains B v s t k T (.inl rfl) m.left kb u n l
  exact h.retains B v s t k U (.inr rfl) m.right kb u n l
end IU1634.Internal
