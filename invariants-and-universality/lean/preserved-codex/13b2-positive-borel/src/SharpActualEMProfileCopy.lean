import SharpActualEMFailurePrefix
import SharpActualEMLimitClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i K O C E S g n x : V.obj}

/-- Pairing and union at a limit need no assumption that omega is a
member of the level. -/
theorem sharp_actual_em_limit_pair_union (oi : V.Ordinal i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (level : relativeLast V (sharpMarkedDefBase V A) i K) :
    (∀ x y, V.mem x K → V.mem y K → V.mem (V.pair x y) K) ∧
    ∀ x, V.mem x K → V.mem (V.sUnion x) K := by
  obtain ⟨F,hist,last⟩ := level
  have stages := sharp_actual_em_history_stages oi hist
  have next := fun {b X} => sharp_actual_em_limit_next (b := b) (Y := X) oi lim hist last
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have cover := (rule _ _ last).2 lim
  have st (b X : V.obj) (bi : V.mem b i) (bx : V.atPair F b X) :=
    stages b ((V.mem_succ _ _).mpr (.inl bi)) X bx
  constructor
  · intro u v uk vk
    obtain ⟨b,X,bi,bx,ux⟩ := (cover _).mp uk
    obtain ⟨c,Y,ci,cy,vy⟩ := (cover _).mp vk
    have common : ∃ d D, V.mem d i ∧ V.atPair F d D ∧ V.mem u D ∧ V.mem v D := by
      rcases oi.2.2 _ _ bi ci with e|bc|cb
      · subst c
        exact ⟨b,Y,bi,cy,((map_at m bx).symm.trans (map_at m cy)) ▸ ux,vy⟩
      · exact ⟨c,Y,ci,cy,(st _ _ ci cy).2.1 _ _ bc bx _ ux,vy⟩
      · exact ⟨b,X,bi,bx,ux,(st _ _ bi bx).2.1 _ _ cb cy _ vy⟩
    obtain ⟨_,_,di,dd,ud,vd⟩ := common
    obtain ⟨_,_,_,step,sub⟩ := next di dd
    exact sub _ (sharp_actual_em_step_pair step ud vd)
  · intro u uk
    obtain ⟨b,X,bi,bx,ux⟩ := (cover _).mp uk
    obtain ⟨_,_,_,step,sub⟩ := next bi bx
    exact sub _ (sharp_actual_em_step_union step (st _ _ bi bx).1 ux)

private def profileSet (V : ZFCModel.{0}) (K b x p m : V.obj) : Prop :=
  ∃ y, V.mem y K ∧ ∀ v, V.mem v y ↔
    v = b ∨ V.mem v x ∧ ∃ l, V.mem l m ∧ V.atPair p l v

/-- Adjoin exactly the positive entries of a coded prefix to the
singleton of the fresh ordinal. Induction is internal to the model. -/
private theorem profileSet_exists {p b m : V.obj}
    (pair : ∀ u v, V.mem u K → V.mem v K → V.mem (V.pair u v) K)
    (union : ∀ u, V.mem u K → V.mem (V.sUnion u) K)
    (bk : V.mem b K) (pm : V.Map p V.omega K) (mw : V.mem m V.omega) (x : V.obj) :
    profileSet V K b x p m := by
  obtain ⟨N,read⟩ := V.cut V.omega (push K (push b (push x (V.env p))))
    (fun s => ¬ profileSet V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold profileSet; int16410)
  change ∀ r, V.mem r N ↔ V.mem r V.omega ∧ ¬ profileSet V K b x p r at read
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,rn,least⟩ := V.laws.foundation N (nonempty_set ((read m).mpr ⟨mw,bad⟩))
  obtain ⟨rw,fail⟩ := (read _).mp rn
  apply fail
  rcases V.pred r rw with rfl|⟨u,uw,rfl⟩
  · refine ⟨_,pair b b bk bk,fun v => ?_⟩
    rw [V.laws.pair_spec]
    constructor
    · exact fun h => .inl (h.elim id id)
    · rintro (e|⟨_,l,le,_⟩)
      · exact .inl e
      · exact (V.laws.empty_spec l le).elim
  have prev : profileSet V K b x p u := Classical.byContradiction fun no =>
    least _ ((V.mem_succ _ _).mpr (.inr rfl)) ((read _).mpr ⟨uw,no⟩)
  obtain ⟨y,yk,old⟩ := prev
  obtain ⟨vk,uv⟩ := pm.2 u uw
  have add : ∃ z, V.mem z K ∧ ∀ t, V.mem t z ↔ V.mem t y ∨ t = V.app p u ∧ V.mem t x := by
    by_cases pos : V.mem (V.app p u) x
    · refine ⟨_,union _ (pair _ _ yk (pair _ _ vk vk)),fun t => ?_⟩
      rw [V.laws.union_spec]
      constructor
      · rintro ⟨q,qp,tq⟩
        rcases (V.laws.pair_spec _ _ _).mp qp with rfl|rfl
        · exact .inl tq
        · have e := ((V.laws.pair_spec _ _ _).mp tq).elim id id
          exact .inr ⟨e,e.symm ▸ pos⟩
      · rintro (ty|⟨e,_⟩)
        · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),ty⟩
        · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl e)⟩
    · exact ⟨y,yk,fun t => ⟨Or.inl,fun h => h.elim id (fun q => (pos (q.1 ▸ q.2)).elim)⟩⟩
  obtain ⟨z,zk,step⟩ := add
  refine ⟨z,zk,fun t => ?_⟩
  rw [step,old]
  constructor
  · rintro ((e|⟨tx,l,lu,lt⟩)|⟨e,tx⟩)
    · exact .inl e
    · exact .inr ⟨tx,l,(V.mem_succ _ _).mpr (.inl lu),lt⟩
    · exact .inr ⟨tx,u,(V.mem_succ _ _).mpr (.inr rfl),e.symm ▸ uv⟩
  · rintro (e|⟨tx,l,ls,lt⟩)
    · exact .inl (.inl e)
    rcases (V.mem_succ _ _).mp ls with lu|rfl
    · exact .inl (.inr ⟨tx,l,lu,lt⟩)
    · exact .inr ⟨(map_at pm lt).symm,tx⟩

/-- Match the incoming membership profile of any x on the retained
prefix and its default. The fresh ordinal b keeps the copy outside the
earlier transitive level containing all retained values and the mark. -/
theorem sharp_actual_em_profile_copy (f : sharpEMCutFrame V A i K O C E S)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (ak : V.mem A K)
    (gm : V.Map g V.omega K) (nw : V.mem n V.omega) (x : V.obj) :
    ∃ h y, V.Map h V.omega K ∧ (∀ l, V.mem l n → V.app g l = V.app h l) ∧
      V.mem y K ∧ y ≠ A ∧ ¬ V.mem y A ∧ ∀ l, V.mem l V.omega →
        y ≠ V.app h l ∧ ¬ V.mem y (V.app h l) ∧ (V.mem (V.app h l) x ↔ V.mem (V.app h l) y) := by
  have oi := f.1.1
  have level := sharp_actual_em_order_last f.1.2
  obtain ⟨pair,union⟩ := sharp_actual_em_limit_pair_union oi lim level
  obtain ⟨p,pm,gp⟩ := sharp_assignment_push_exists ak gm
  have sw := V.laws.infinity.1.2 n nw
  obtain ⟨b,B,bi,base,_,zero,vals⟩ :=
    sharp_actual_em_internal_prefix_bound oi lim level pm sw
  have ob := ord_mem oi bi
  obtain ⟨H,hist,last⟩ := base
  obtain ⟨tr,_,seg⟩ := sharp_actual_em_history_stages ob hist b
    ((V.mem_succ _ _).mpr (.inr rfl)) B last
  have out : ¬ V.mem b B := fun bb => IU16410.not_self V b ((seg _ ob).mp bb)
  obtain ⟨F,fh,fl⟩ := level
  have bk := (sharp_actual_em_history_stages oi fh i
    ((V.mem_succ _ _).mpr (.inr rfl)) K fl).2.2 b ob |>.mpr bi
  obtain ⟨y,yk,profile⟩ := profileSet_exists pair union bk pm sw x
  have by' := (profile b).mpr (.inl rfl)
  have fresh : ¬ V.mem y B := fun yb => out (tr _ yb _ by')
  have ab : V.mem A B := map_at pm gp.1 ▸ zero
  obtain ⟨h,rel⟩ := V.relate V.omega K (push n (push g (V.env A)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega K h (fun l v => (V.mem l n → V.atPair g l v) ∧
    (¬ V.mem l n → v = A)) at rel
  obtain ⟨hm,read⟩ := rel.map (fun l lw => by
    by_cases ln : V.mem l n
    · exact ⟨_,(gm.2 _ lw).1,⟨fun _ => (gm.2 _ lw).2,fun no => (no ln).elim⟩,
        fun _ _ q => (map_at gm (q.1 ln)).symm⟩
    · exact ⟨A,ak,⟨fun pos => (ln pos).elim,fun _ => rfl⟩,fun _ _ q => q.2 ln⟩)
  refine ⟨h,y,hm,fun l ln => map_at gm ((read l (V.omega_ord.1 _ nw _ ln)).1 ln),
    yk,fun e => fresh (e.symm ▸ ab),fun ya => fresh (tr _ ab _ ya),fun l lw => ?_⟩
  have hit : ∃ q, V.mem q (V.succ n) ∧ V.atPair p q (V.app h l) := by
    by_cases ln : V.mem l n
    · have sn := (sharp_em_succ_le (ord_mem V.omega_ord lw) (ord_mem V.omega_ord nw) ln).symm
      exact ⟨_,(V.mem_succ _ _).mpr sn,gp.2 _ _ _ lw rfl ((read l lw).1 ln)⟩
    · have es : V.mem V.empty (V.succ n) := by
        rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with eq|en|ne
        · exact (V.mem_succ _ _).mpr (.inr eq)
        · exact (V.mem_succ _ _).mpr (.inl en)
        · exact (V.laws.empty_spec _ ne).elim
      exact ⟨_,es,((read l lw).2 ln).symm ▸ gp.1⟩
  obtain ⟨q,qs,qv⟩ := hit
  have vb : V.mem (V.app h l) B := map_at pm qv ▸ vals _ qs
  refine ⟨fun e => fresh (e.symm ▸ vb),fun yv => fresh (tr _ vb _ yv),
    fun vx => (profile _).mpr (.inr ⟨vx,q,qs,qv⟩),fun vy => ?_⟩
  exact ((profile _).mp vy).elim (fun e => (out (e ▸ vb)).elim) And.left

end IU13B2.Dyadic.InternalTree.Loom
