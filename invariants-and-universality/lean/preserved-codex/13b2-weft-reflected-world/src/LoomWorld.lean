import LoomCandidate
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

open Fragment

theorem compose_in (h : Universe V k d H) (x : V.mem f H) (y : V.mem g H)
    (i : V.Map f A B) (j : V.Map g B T) :
    ∃ w, V.mem w H ∧ V.Map w A T ∧ ∀ t, V.mem t A → V.app w t = V.app g (V.app f t) := by
  have a : V.mem A H := h.subset (InternalTree.small_union h (InternalTree.small_union h x))
    (fun u m => (V.laws.union_spec _ _).mpr ⟨V.pair u u,
      (V.laws.union_spec _ _).mpr ⟨_,(i.2 _ m).2,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩)
  obtain ⟨_,e⟩ := V.relate A T (push f (V.env g))
    (fun s => ∃ t, V.atPair (s 2) (s 0) t ∧ V.atPair (s 3) t (s 1)) (by int16410)
  change V.Rel A T _ (fun x z => ∃ t, V.atPair f x t ∧ V.atPair g t z) at e
  obtain ⟨w,o,l⟩ := select e (fun _ b => ⟨_,(j.2 _ (i.2 _ b).1).1,_,
    (i.2 _ b).2,(j.2 _ (i.2 _ b).1).2⟩)
  have eq (t) (m : V.mem t A) : V.app w t = V.app g (V.app f t) := by
    obtain ⟨_,e,d⟩ := l _ m
    rw [map_at i e,map_at j d]
  refine ⟨_,small_map h a o ?_,o,eq⟩
  intro t m
  obtain ⟨_,_,u⟩ := l _ m
  exact (components h.transitive (h.transitive _ y _ u)).2

theorem world_fragment (h : Universe V k d H) (ω : V.mem V.omega H) :
    FirstTrace.Fragment V H := by
  have o := regular_ops h ω
  refine ⟨h.transitive,ω,h.pair,InternalTree.small_union h,o.diff,o.product,?_,?_,compose_in h,?_⟩
  · intro a b i _
    obtain ⟨_,s⟩ := V.cut a (V.env b) (fun z => V.sub (z 1) (z 0)) (by int16410)
    exact ⟨_,h.subset i (fun _ l => ((s _).mp l).1),s⟩
  · intro a b i _
    obtain ⟨_,s⟩ := V.cut a (V.env b) (fun z => V.sub (z 0) (z 1)) (by int16410)
    exact ⟨_,h.subset i (fun _ l => ((s _).mp l).1),s⟩
  obtain ⟨_,_,x,y,z⟩ := V.split_omega
  exact ⟨_,_,small_map h ω x (fun _ i => o.nat (x.2 _ i).1),
    small_map h ω y (fun _ i => o.nat (y.2 _ i).1),x,y,z⟩

end IU13B2.Dyadic.InternalTree.Loom
