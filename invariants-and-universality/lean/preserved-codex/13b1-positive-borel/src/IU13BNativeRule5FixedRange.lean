import IU13BNativeRule5QuotientSelected
import IU13BNativeRule5OriginalParameter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Every internal tuple of seeds is fixed once the whole lower level
is in the range. The arity may be nonstandard. -/
theorem finite_seed_rank {W α n z : V.obj} (ha : Inaccessible V α) (w : levels V α W)
    (nw : V.mem n V.omega) (m : V.Map z n α) :
    V.mem z (V.app W α) := by
  classical
  have o := ha.1.1
  have mem := w.ordinals o (at_top _ _)
  have zero := mem _ (o.1 _ ha.2.1 _ V.laws.infinity.1.1)
  obtain ⟨a,r⟩ := V.relate V.omega (V.app W α) (push n (push z (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by sets16410)
  change V.Rel V.omega (V.app W α) a (fun i x =>
    (V.mem i n ∧ V.atPair z i x) ∨ (¬ V.mem i n ∧ x = V.empty)) at r
  obtain ⟨am,read⟩ := r.map (by
    intro i _
    by_cases iq : V.mem i n
    · exact ⟨_,mem _ (m.2 _ iq).1,.inl ⟨iq,(m.2 _ iq).2⟩,
        fun _ _ h => h.elim (fun h => (map_at m h.2).symm) (fun h => (h.1 iq).elim)⟩
    · exact ⟨V.empty,zero,.inr ⟨iq,rfl⟩,
        fun _ _ h => h.elim (fun h => (iq h.1).elim) And.right⟩)
  obtain ⟨b,ba,_,bound⟩ := Scope.finite_envelope o w zero nw am
  have sb := inaccessible_succ_mem ha ba
  have sub : V.Map z n (V.app W (V.succ b)) := by
    refine ⟨m.1,fun i iq => ⟨?_,(m.2 _ iq).2⟩⟩
    obtain hit|bad := read _ (V.omega_ord.1 _ nw _ iq)
    · rw [map_at m hit.2]
      exact (w.2 _ (below_top sb) _).mpr ⟨b,at_top _ _,bound _ iq⟩
    · exact (bad.1 iq).elim
  exact rank_map_mem ha w (mem _ (o.1 _ ha.2.1 _ nw))
    ((w.2 _ (at_top _ _) _).mpr ⟨_,sb,fun _ x => x⟩) sub

/-- A collapse of the actual evaluation range, outside U. -/
structure RangeIso (V : ZFCModel.{0}) (Z T G : V.obj) : Prop where
  map : V.Map G Z T
  onto : V.Onto G Z T
  inj : V.InjOn G Z
  trans : V.isTrans T
  mem : ∀ x y, V.mem x Z → V.mem y Z →
    (V.mem (V.app G x) (V.app G y) ↔ V.mem x y)

theorem RangeIso.fixed {Z T G X : V.obj} (e : RangeIso V Z T G)
    (tr : V.isTrans X) (incl : V.sub X Z) :
    ∀ x, V.mem x X → V.app G x = x := by
  intro x xx
  apply Classical.byContradiction
  intro ne
  obtain ⟨D,d⟩ := V.cut X (V.env G)
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ y ≠ s 0) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x X ∧ ∃ y, V.atPair G x y ∧ y ≠ x at d
  have bad := (d _).mpr ⟨xx,_,(e.map.2 _ (incl _ xx)).2,ne⟩
  obtain ⟨u,ud,min⟩ := V.laws.foundation D (fun eq => V.laws.empty_spec _ (eq ▸ bad))
  obtain ⟨ux,y,gy,neq⟩ := (d _).mp ud
  have uz := incl _ ux
  have prior (z) (zu : V.mem z u) : V.app G z = z := by
    apply Classical.byContradiction
    intro n
    exact min _ zu ((d _).mpr ⟨tr _ ux _ zu,_,(e.map.2 _ (incl _ (tr _ ux _ zu))).2,n⟩)
  apply neq
  rw [← map_at e.map gy]
  apply V.laws.ext
  intro z
  constructor
  · intro zs
    obtain ⟨w,wz,rfl⟩ := e.onto _ (e.trans _ (e.map.2 _ uz).1 _ zs)
    have wu := (e.mem _ _ wz uz).mp zs
    exact (prior w wu).symm ▸ wu
  · intro zu
    have gz := (e.mem _ _ (incl _ (tr _ ux _ zu)) uz).mpr zu
    rw [prior z zu] at gz
    exact gz

end IU13B1.RankClock.Rule5
