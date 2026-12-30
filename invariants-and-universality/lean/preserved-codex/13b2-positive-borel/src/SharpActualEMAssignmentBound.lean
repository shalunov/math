import SharpActualEMBoundedHistory

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i U g n : V.obj}

private def emEarlierPrefix (V : ZFCModel.{0}) (F i g x n : V.obj) : Prop :=
  ∃ b K, V.mem b i ∧ V.atPair F b K ∧ V.mem x K ∧
    ∀ j y, V.mem j n → V.atPair g j y → V.mem y K

/-- One earlier level contains the full internal prefix and the default
value at zero. All comparisons are made inside the original history. -/
theorem sharp_actual_em_internal_prefix_bound (oi : V.Ordinal i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (level : relativeLast V (sharpMarkedDefBase V B) i U)
    (gm : V.Map g V.omega U) (nw : V.mem n V.omega) :
    ∃ b K, V.mem b i ∧ relativeLast V (sharpMarkedDefBase V B) b K ∧
      V.sub K U ∧ V.mem (V.app g V.empty) K ∧ ∀ j, V.mem j n → V.mem (V.app g j) K := by
  obtain ⟨F,hist,last⟩ := level
  have stages := sharp_actual_em_history_stages oi hist
  have fm : ∃ W, V.Map F (V.succ i) W ∧
      ∀ b x, V.atPair F b x → relativeHistoryRule V (sharpMarkedDefBase V B) b F x := by
    obtain ⟨_,W,rfl,m,r⟩ := hist
    exact ⟨W,m,r⟩
  obtain ⟨W,m,r⟩ := fm
  have union := (r i U last).2 lim
  have is := (V.mem_succ i i).mpr (.inr rfl)
  have inc (b K c L : V.obj) (ci : V.mem c i) (bc : V.mem b c)
      (bk : V.atPair F b K) (cl : V.atPair F c L) : V.sub K L :=
    (stages c ((V.mem_succ _ _).mpr (.inl ci)) L cl).2.1 b K bc bk
  let x := V.app g V.empty
  obtain ⟨N,read⟩ := V.cut V.omega (push F (push i (push g (V.env x))))
    (fun s => ¬ emEarlierPrefix V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold emEarlierPrefix; int16410)
  change ∀ v, V.mem v N ↔ V.mem v V.omega ∧ ¬ emEarlierPrefix V F i g x v at read
  have bounded : emEarlierPrefix V F i g x n := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨v,vn,least⟩ := V.laws.foundation N (nonempty_set ((read _).mpr ⟨nw,fail⟩))
    obtain ⟨vw,bad⟩ := (read v).mp vn
    apply bad
    rcases V.pred v vw with rfl | ⟨u,uw,rfl⟩
    · obtain ⟨b,K,bi,bk,xk⟩ := (union x).mp (gm.2 _ V.laws.infinity.1.1).1
      exact ⟨b,K,bi,bk,xk,fun _ _ j0 => (V.laws.empty_spec _ j0).elim⟩
    · have prev : emEarlierPrefix V F i g x u :=
        Classical.byContradiction fun nb => least u ((V.mem_succ _ _).mpr (.inr rfl))
          ((read u).mpr ⟨uw,nb⟩)
      obtain ⟨b,K,bi,bk,xk,old⟩ := prev
      obtain ⟨c,L,ci,cl,zl⟩ := (union _).mp (gm.2 u uw).1
      have both : ∃ d D, V.mem d i ∧ V.atPair F d D ∧ V.sub K D ∧ V.sub L D := by
        rcases oi.2.2 _ _ bi ci with e|bc|cb
        · subst c
          have eq := (map_at m bk).symm.trans (map_at m cl)
          subst L
          exact ⟨b,K,bi,bk,fun _ h => h,fun _ h => h⟩
        · exact ⟨c,L,ci,cl,inc _ _ _ _ ci bc bk cl,fun _ h => h⟩
        · exact ⟨b,K,bi,bk,fun _ h => h,inc _ _ _ _ bi cb cl bk⟩
      obtain ⟨d,D,di,dd,kd,ld⟩ := both
      refine ⟨d,D,di,dd,kd _ xk,fun j y js jy => ?_⟩
      rcases (V.mem_succ _ _).mp js with ju|rfl
      · exact kd y (old _ _ ju jy)
      · exact map_at gm jy ▸ ld _ zl
  obtain ⟨b,K,bi,bk,xk,values⟩ := bounded
  have ob := ord_mem oi bi
  obtain ⟨H,hh⟩ := sharp_actual_marked_history_base V B b ob
  have bs := (V.mem_succ b b).mpr (.inr rfl)
  have equal := relative_history_coherent ob oi (fun X Y Z l r => by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V B X
    exact (one Y l).trans (one Z r).symm) hh hist b bs ((V.mem_succ _ _).mpr (.inl bi))
  have endAt : V.atPair H b K := by
    obtain ⟨_,_,rfl,hm,_⟩ := hh
    exact (equal.trans (map_at m bk)) ▸ (hm.2 _ bs).2
  exact ⟨b,K,bi,⟨H,hh,endAt⟩,(stages i is U last).2.1 _ _ bi bk,xk,
    fun j jn => values j _ jn (gm.2 _ (V.omega_ord.1 _ nw _ jn)).2⟩

/-- Replace the tail of a coded assignment by its first value, giving
a total omega assignment into one earlier marked level. -/
theorem sharp_actual_em_internal_assignment_bound (oi : V.Ordinal i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (level : relativeLast V (sharpMarkedDefBase V B) i U)
    (gm : V.Map g V.omega U) (nw : V.mem n V.omega) :
    ∃ b K h, V.mem b i ∧ relativeLast V (sharpMarkedDefBase V B) b K ∧
      V.Map h V.omega K ∧ ∀ j, V.mem j n → V.app g j = V.app h j := by
  obtain ⟨b,K,bi,bk,_,zk,values⟩ := sharp_actual_em_internal_prefix_bound oi lim level gm nw
  let z := V.app g V.empty
  obtain ⟨h,r⟩ := V.relate V.omega K (push n (push g (V.env z)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega K h (fun j y => (V.mem j n → V.atPair g j y) ∧
    (¬ V.mem j n → y = z)) at r
  obtain ⟨hm,read⟩ := r.map (fun j jw => by
    by_cases jn : V.mem j n
    · exact ⟨_,values j jn,⟨fun _ => (gm.2 _ jw).2,fun no => (no jn).elim⟩,
        fun _ _ h => (map_at gm (h.1 jn)).symm⟩
    · exact ⟨z,zk,⟨fun j' => (jn j').elim,fun _ => rfl⟩,fun _ _ h => h.2 jn⟩)
  exact ⟨b,K,h,bi,bk,hm,fun j jn => map_at gm ((read j (V.omega_ord.1 _ nw _ jn)).1 jn)⟩

end IU13B2.Dyadic.InternalTree.Loom
