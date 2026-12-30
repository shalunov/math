import SharpActualEMDepthBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A W D F T d g x y a b : V.obj}

/-- Transfer a literal atomic test on a pushed assignment. The mark
predicate tests membership in A at the indicated variable. -/
private theorem profileAtomic {p el er ml mr mk : V.obj}
    (gm : V.Map g V.omega W) (am : V.Map a V.omega W)
    (pa : sharpAssignmentPush V g a x) (pb : sharpAssignmentPush V g b y)
    (ax : ¬ V.mem x A)
    (old : ∀ k, V.mem k V.omega → x ≠ V.app g k ∧ ¬ V.mem x (V.app g k) ∧
      (V.mem (V.app g k) x → V.mem (V.app g k) y))
    (atom : sharpAtomic V el er ml mr mk A p a) :
    sharpAtomic V el er ml mr mk A p b := by
  have slot {i u : V.obj} (iu : V.atPair a i u) :
      (u = x ∧ V.atPair b i y) ∨
        ∃ k, V.mem k V.omega ∧ u = V.app g k ∧ V.atPair b i u := by
    rcases V.pred i (pair_domain am iu).1 with rfl|⟨k,kw,rfl⟩
    · exact .inl ⟨(map_at am iu).symm.trans (map_at am pa.1),pb.1⟩
    have eq := (map_at am iu).symm.trans (map_at am (pa.2 _ _ _ kw rfl (gm.2 _ kw).2))
    exact .inr ⟨k,kw,eq,eq.symm ▸ pb.2 _ _ _ kw rfl (gm.2 _ kw).2⟩
  rcases atom with ⟨i,j,u,li,rj,iu,ju⟩|⟨i,j,u,v,li,rj,iu,jv,uv⟩|⟨i,u,mi,iu,ua⟩
  · left
    rcases slot iu with ⟨ex,iy⟩|⟨k,kw,eg,iu'⟩
    · rcases slot ju with ⟨_,jy⟩|⟨l,lw,eq,_⟩
      · exact ⟨i,j,y,li,rj,iy,jy⟩
      exact ((old _ lw).1 (ex.symm.trans eq)).elim
    rcases slot ju with ⟨ex,_⟩|⟨_,_,_,ju'⟩
    · exact ((old _ kw).1 (ex.symm.trans eg)).elim
    exact ⟨i,j,u,li,rj,iu',ju'⟩
  · right
    left
    rcases slot iu with ⟨rfl,iy⟩|⟨k,kw,eg,iu'⟩
    · rcases slot jv with ⟨rfl,_⟩|⟨l,lw,eq,_⟩
      · exact (IU16410.not_self V _ uv).elim
      exact ((old _ lw).2.1 (eq ▸ uv)).elim
    rcases slot jv with ⟨rfl,jy⟩|⟨_,_,_,jv'⟩
    · exact ⟨i,j,_,_,li,rj,iu',jy,eg.symm ▸ (old _ kw).2.2 (eg ▸ uv)⟩
    exact ⟨i,j,_,_,li,rj,iu',jv',uv⟩
  · rcases slot iu with ⟨eq,_⟩|⟨_,_,_,iu'⟩
    · exact (ax (eq ▸ ua)).elim
    exact .inr (.inr ⟨i,u,mi,iu',ua⟩)

/-- Agreement on all atomic nodes suffices even for nonstandard
implication depth. Separate the ranks of nodes where the two rows differ. -/
theorem sharp_actual_em_profile_truth (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A W D F T)
    (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (atoms : ∀ p, V.mem p G.C →
      (sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A p a ↔
       sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A p b)) :
    V.atPair T d a ↔ V.atPair T d b := by
  obtain ⟨L,lc,dl,closed⟩ := qf
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G f
  obtain ⟨Bad,bad⟩ := V.cut V.omega (push G.K (push L (push T (push a (V.env b)))))
    (fun s => ∃ p, V.atPair (s 1) p (s 0) ∧ V.mem p (s 2) ∧
      ¬ (V.atPair (s 3) p (s 4) ↔ V.atPair (s 3) p (s 5))) (by int16410)
  change ∀ r, V.mem r Bad ↔ V.mem r V.omega ∧ ∃ p, V.atPair G.K p r ∧ V.mem p L ∧
    ¬ (V.atPair T p a ↔ V.atPair T p b) at bad
  have rank {p : V.obj} (pl : V.mem p L) (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
      V.mem (V.app G.K p) Bad := by
    have k := G.rank.2 _ (lc _ pl)
    exact (bad _).mpr ⟨k.1,p,k.2,pl,diff⟩
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,ib,least⟩ := V.laws.foundation Bad (nonempty_set (rank dl diff))
  obtain ⟨_,p,pi,pl,fail⟩ := (bad _).mp ib
  have pc := lc _ pl
  obtain ⟨down,no⟩ := closed _ pl
  have near {q : V.obj} (edge : V.atPair G.Fl p q ∨ V.atPair G.Fr p q) :
      V.atPair T q a ↔ V.atPair T q b := by
    have ql := down _ edge
    have qi := G.decrease _ _ pc (lc _ ql) (edge.imp_right Or.inl)
    rw [map_at G.rank pi] at qi
    exact Classical.byContradiction fun ne => least _ qi (rank ql ne)
  apply fail
  rw [read.step _ _ pc am,read.step _ _ pc bm]
  unfold sharpEMClause
  refine or_congr (atoms _ pc) (or_congr ?_ ?_)
  · refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun l => and_congr_right fun r => ?_
    exact imp_congr (near (.inl l)) (near (.inr r))
  · exact iff_of_false (fun h => no _ h.1.choose_spec.2) (fun h => no _ h.1.choose_spec.2)

/-- Fresh values with the same membership profile over the assignment
give identical quantifier-free instances at the actual marked frame. -/
theorem sharp_actual_em_profile_inst (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A W D F T)
    (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (gm : V.Map g V.omega W) (xw : V.mem x W) (yw : V.mem y W)
    (ax : ¬ V.mem x A) (ay : ¬ V.mem y A)
    (old : ∀ k, V.mem k V.omega → x ≠ V.app g k ∧ y ≠ V.app g k ∧
      ¬ V.mem x (V.app g k) ∧ ¬ V.mem y (V.app g k) ∧
      (V.mem (V.app g k) x ↔ V.mem (V.app g k) y)) :
    sharpEMInst V W T d g x ↔ sharpEMInst V W T d g y := by
  obtain ⟨a,am,pa⟩ := sharp_assignment_push_exists xw gm
  obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yw gm
  have same : V.atPair T d a ↔ V.atPair T d b := by
    apply sharp_actual_em_profile_truth G f qf am bm
    intro p _
    constructor
    · apply profileAtomic gm am pa pb ax
      intro k kw
      obtain ⟨ne,_,nx,_,eq⟩ := old _ kw
      exact ⟨ne,nx,eq.mp⟩
    · apply profileAtomic gm bm pb pa ay
      intro k kw
      obtain ⟨_,ne,_,ny,eq⟩ := old _ kw
      exact ⟨ne,ny,eq.mpr⟩
  constructor
  · rintro ⟨t,tm,pt,sat⟩
    exact ⟨b,bm,pb,same.mp (sharp_assignment_push_unique gm tm am pt pa ▸ sat)⟩
  · rintro ⟨t,tm,pt,sat⟩
    exact ⟨a,am,pa,same.mpr (sharp_assignment_push_unique gm tm bm pt pb ▸ sat)⟩

end IU13B2.Dyadic.InternalTree.Loom
