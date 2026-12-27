import DouchaSweepActionGraph16410

/-! Execute the actual ranked actions of one positive depth. Every
state and edge lives in the same membership model as the two words. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private theorem action_node_in {n N depth lo hi level len A ro active rights count plan j : M.obj}
    (D : DepthRoster M N depth lo hi level len A ro)
    (A' : DepthActionPlan M n len ro lo hi active rights count plan) (ji : M.mem j count) :
    M.mem (M.app ro (M.app plan j)) N ∧ M.app depth (M.app ro (M.app plan j)) = level :=
  (D.levelSet _).mp (D.map.2 _ (A'.subset _ (A'.internal.map.2 _ ji).1)).1

private theorem rootless_at_depth {N space parent depth paths node level : M.obj}
    (T : InternalParentCode M N space parent depth paths) (levelnz : level ≠ M.empty)
    (eq : M.app depth node = level) : node ≠ M.empty := by
  intro h
  exact levelnz (eq.symm.trans ((congrArg (M.app depth) h).trans T.depthRoot))

/-- Actual one-depth normalization. Earlier scheduled values, strictly
deeper values, the paired cut tape and the fixed products are retained
at every step in a real model-internal history. In the full-cover case
the unique unprocessed final node is handled by the checked telescope. -/
theorem execute_one_depth {B L R U : GroupCode M}
    {k f g d e n flags costs Q N space parent depth paths lo hi x l r p q val level : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (levelnz : level ≠ M.empty)
    (F : M.Map flags n M.two) (C : M.Map costs n Q)
    (start : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l r p q val) :
    ∃ len A ro active rights count plan Box Good Keys Edge history l' r' p' q' new,
      DepthRoster M N depth lo hi level len A ro ∧
      DepthActionPlan M n len ro lo hi active rights count plan ∧
      M.Rel (M.succ count) Box Good (fun i s =>
        RawSweepGood M B.carrier L.carrier R.carrier U.carrier U.mul U.id M.omega M.empty
          d e n (M.succ n) flags costs N space parent depth paths lo hi x U.id plan ro B.id level val i s) ∧
      M.Product count Box Keys ∧ M.Rel Keys Box Edge (RawSweepAction M N lo hi B.mul B.inv plan ro rights) ∧
      SweepRun M Box Good Edge (PackState M l r p q val) count history ∧
      M.app history count = PackState M l' r' p' q' new ∧
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l' r' p' q' new ∧
      (∀ t, M.mem t N → M.app depth t = level → M.app new t = B.id) ∧
      (∀ t, M.mem t N → M.mem level (M.app depth t) → M.app new t = M.app val t) := by
  classical
  obtain ⟨len,A,ro,D⟩ := sorted_depth_roster hn levelnz start.tree start.balance.geometry
  obtain ⟨active,rights,count,plan,AP⟩ := concrete_depth_action_plan hn levelnz start.tree D
  obtain ⟨Box,box⟩ := sweep_state_box M n N U.carrier B.carrier
  obtain ⟨Good,G⟩ := sweep_good_graph M N Box count B.carrier L.carrier R.carrier U.carrier U.mul U.id
    d e n flags costs space parent depth paths lo hi x U.id plan ro B.id level val
  obtain ⟨Keys,Edge,K,E⟩ := sweep_action_graph M N lo hi B.mul B.inv plan ro rights count Box
  let initial := PackState M l r p q val
  have initialBox : M.mem initial Box := box _ _ _ _ _
    start.leftWord start.rightWord start.leftScan.map start.rightScan.map start.tree.valueMap
  have good0 : M.atPair Good M.empty initial := (G.2 _ _ (collapse_zero_bound AP.internal.length) initialBox).mpr
    ⟨l,r,p,q,val,(raw_pack_state_iff).mpr rfl,(raw_slim_state_iff hn rfl F C IB.sub).mpr start,
      fun j _ _ bad => (M.laws.empty_spec j bad).elim,fun _ _ _ _ _ _ eq => eq⟩
  have nodeSub : M.sub A N := fun node ha => ((D.levelSet _).mp ha).1
  have idEq : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
  have serial (i state : M.obj) (ii : M.mem i count) (st : M.mem state Box) (hg : M.atPair Good i state) :
      ∃ newState, M.mem newState Box ∧ M.atPair Good (M.succ i) newState ∧ IndexedMove M Edge i state newState := by
    have iTop : M.mem i (M.succ count) := (M.mem_succ _ _).mpr (.inl ii)
    have nxt := budget_succ_in_prefix AP.internal.length ii
    obtain ⟨l0,r0,p0,q0,v0,packed,rs,done,deep⟩ := (G.2 _ _ iTop st).mp hg
    have old := (raw_slim_state_iff hn rfl F C IB.sub).mp rs
    let j := M.app plan i
    let node := M.app ro j
    have ja := (AP.internal.map.2 _ ii).1
    have jl := AP.subset j ja
    have nt := action_node_in D AP ii
    have nr := rootless_at_depth old.tree.parentCode levelnz nt.2
    have nl := old.tree.nonempty_nonroot node nt.1 nr
    have oldB := (old.tree.valueMap.2 _ nt.1).1
    obtain ⟨cut,a,cn,cnz,dir,rawDir⟩ :
        ∃ cut a, M.mem cut n ∧ cut ≠ M.empty ∧
          ((cut = M.app hi node ∧ a = M.app v0 node) ∨
           (cut = M.app lo node ∧ a = B.inverse (M.app v0 node))) ∧
          ((M.mem j rights ∧ M.atPair hi node cut ∧ M.atPair v0 node a) ∨
           (¬M.mem j rights ∧ M.atPair lo node cut ∧ ∃ v, M.atPair v0 node v ∧ M.atPair B.inv v a)) := by
      by_cases right : M.mem j rights
      · exact ⟨_,_,AP.rightLegal j ja right,nonempty_set nl,.inl ⟨rfl,rfl⟩,
          .inl ⟨right,(old.tree.hiMap.2 _ nt.1).2,(old.tree.valueMap.2 _ nt.1).2⟩⟩
      · exact ⟨_,_,collapse_cut_below hn (old.tree.hiMap.2 _ nt.1).1 nl,AP.leftLegal j ja right,
          .inr ⟨rfl,rfl⟩,.inr ⟨right,(old.tree.loMap.2 _ nt.1).2,_,
            (old.tree.valueMap.2 _ nt.1).2,(B.unary.2 _ oldB).2⟩⟩
    obtain ⟨l1,r1,p1,q1,v1,fresh,read,used⟩ := slim_state_move IB IL IR baseL baseR DL DR hn nt.1 old cn cnz dir
    have stepsub : M.sub i count := M.omega_ord.2.1 _ AP.internal.length _ ii
    have processed := (raw_done_iff AP.internal.map D.map old.tree.valueMap stepsub AP.subset nodeSub).mp done
    have keepProcessed (m : M.obj) (mi : M.mem m i) : M.app v1 (M.app ro (M.app plan m)) = M.app v0 (M.app ro (M.app plan m)) := by
      let s := M.app plan m
      have mc := stepsub _ mi
      have sa := (AP.internal.map.2 _ mc).1
      have si := AP.subset _ sa
      have oldFirst := (AP.internal.order m i mc ii).mp mi
      rcases rawDir with ⟨jr,hiRead,_⟩|⟨jl',loRead,_⟩
      · have eqR : LevelEnd M ro hi j = cut := map_at old.tree.hiMap hiRead
        rcases oldFirst with ⟨_,no|ord⟩|⟨_,no,_⟩
        · exact (no jr).elim
        · exact right_step_preserves_earlier hn levelnz old.tree D si jl ord (eqR.symm ▸ read)
        · exact (no jr).elim
      · have eqL : LevelStart M ro lo j = cut := map_at old.tree.loMap loRead
        rcases oldFirst with ⟨sr,_⟩|⟨_,_,ord⟩
        · exact left_step_preserves_right_prefix hn levelnz old.tree D si jl
            (AP.strictSplit s j sa ja sr jl') (eqL.symm ▸ read)
        · exact left_step_preserves_later hn levelnz old.tree D si jl ord (eqL.symm ▸ read)
    have newDone : RawDone M plan ro v1 B.id (M.succ i) := by
      apply (raw_done_iff AP.internal.map D.map fresh.tree.valueMap ?_ AP.subset nodeSub).mpr
      · intro j' jt
        rcases (M.mem_succ _ _).mp jt with past|eq
        · exact (keepProcessed _ past).trans (processed j' past)
        · exact eq ▸ used
      · intro j' jj
        exact ((M.mem_succ _ _).mp jj).elim (stepsub _) (fun eq => eq.symm ▸ ii)
    have earlierDeep := (raw_deeper_keeps_iff old.tree.parentCode.depthMap start.tree.valueMap old.tree.valueMap).mp deep
    have newDeep : RawDeeperKeeps M N depth level val v1 := by
      apply (raw_deeper_keeps_iff old.tree.parentCode.depthMap start.tree.valueMap fresh.tree.valueMap).mpr
      intro t tn td
      have side := dir.imp And.left And.left
      have unchanged := deep_values_survive_transfer hn old.tree old.balance.geometry nt.1 nr tn
        (nt.2.symm ▸ td) (side.elim Or.inr Or.inl) read
      exact unchanged.trans (earlierDeep _ tn td)
    let result := PackState M l1 r1 p1 q1 v1
    have memResult : M.mem result Box := box _ _ _ _ _
      fresh.leftWord fresh.rightWord fresh.leftScan.map fresh.rightScan.map fresh.tree.valueMap
    have newGood := (G.2 _ _ nxt memResult).mpr ⟨l1,r1,p1,q1,v1,raw_pack_state_iff.mpr rfl,
      (raw_slim_state_iff hn rfl F C IB.sub).mpr fresh,newDone,newDeep⟩
    have aB : M.mem a B.carrier :=
      dir.elim (fun h => h.2.symm ▸ oldB) (fun h => h.2.symm ▸ inverse_mem B oldB)
    have exclusive (t : M.obj) (kN : M.mem t N) (lc : M.app lo t = cut) : M.app hi t ≠ cut := by
      intro hc
      by_cases zero : t = M.empty
      · exact not_self M n (((zero ▸ hc).symm.trans old.tree.rootHi) ▸ cn)
      · have bad : M.mem cut cut := by
          simpa only [lc,hc] using old.tree.nonempty_nonroot t kN zero
        exact not_self M cut bad
    have key := (K _).mpr ⟨i,state,ii,st,rfl⟩
    have rawStep := raw_sweep_value_move_of_readback B old.tree.loMap old.tree.hiMap
      old.tree.valueMap fresh.tree.valueMap aB exclusive read
    exact ⟨result,memResult,newGood,_,rfl,(E.2 _ _ key memResult).mpr
      ⟨i,state,l0,r0,p0,q0,v0,l1,r1,p1,q1,v1,j,node,cut,a,B.inverse a,
        rfl,packed,raw_pack_state_iff.mpr rfl,(AP.internal.map.2 _ ii).2,(D.map.2 _ jl).2,
        rawDir,(B.unary.2 _ aB).2,rawStep⟩⟩
  obtain ⟨history,Run⟩ := internal_serial_sweep_run AP.internal.length initialBox good0 serial
  have cTop : M.mem count (M.succ count) := (M.mem_succ _ _).mpr (.inr rfl)
  have atBox := (Run.map.2 _ cTop).1
  obtain ⟨l',r',p',q',new,packed,H,Dn,De⟩ := (G.2 _ _ cTop atBox).mp (Run.stays _ cTop)
  have actual := (raw_slim_state_iff hn rfl F C IB.sub).mp H
  have Done := (raw_done_iff AP.internal.map D.map actual.tree.valueMap (fun _ p => p) AP.subset nodeSub).mp Dn
  have finishActive (rank : M.obj) (rankA : M.mem rank active) : M.app new (M.app ro rank) = B.id := by
    obtain ⟨j,jc,jr⟩ := AP.internal.onto rank rankA
    exact jr ▸ Done j jc
  have all : ∀ t, M.mem t N → M.app depth t = level → M.app new t = B.id := by
    intro t tn hl
    have tA := (D.levelSet _).mpr ⟨tn,hl⟩
    obtain ⟨i,ii,iT⟩ := D.onto _ tA
    suffices h : M.app new (M.app ro i) = B.id by exact iT ▸ h
    rcases AP.activeScope with eq|⟨last,ac,eq,first,final,adj⟩
    · exact finishActive i (eq.symm ▸ ii)
    · rcases (M.mem_succ _ _).mp (eq ▸ ii) with earlier|lastEq
      · exact finishActive i (ac.symm ▸ earlier)
      · subst i
        have earlier (j : M.obj) (jl : M.mem j last) : M.app new (M.app ro j) = U.id :=
          (finishActive j (ac.symm ▸ jl)).trans idEq
        exact (covered_last_value_is_identity U actual.tree actual.rightScan D IB.sub eq first final adj
          earlier actual.rightValue).trans idEq.symm
  exact ⟨len,A,ro,active,rights,count,plan,Box,Good,Keys,Edge,history,l',r',p',q',new,D,AP,G,K,E,Run,
    raw_pack_state_iff.mp packed,actual,all,(raw_deeper_keeps_iff actual.tree.parentCode.depthMap
      start.tree.valueMap actual.tree.valueMap).mp De⟩

end IU16410.DouchaMixed

