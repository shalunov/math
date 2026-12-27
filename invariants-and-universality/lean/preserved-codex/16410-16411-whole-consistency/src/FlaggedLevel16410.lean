import FlaggedSweep16410

/-! Strengthening of DouchaExecuteOneDepth16410 with canonical flags.
Reuse its public scheduling and preservation lemmas on the restricted
box. Only the final state is needed, so induction uses serial_end. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem flagged_level {B L R U : GroupCode M}
    {k f g d e n flags costs Q N space parent depth paths lo hi x l r p q val level : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (levelnz : level ≠ M.empty)
    (F : M.Map flags n M.two) (C : M.Map costs n Q)
    (canonical : Canonical M B.carrier flags n r)
    (start : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l r p q val) :
    ∃ l' r' p' q' new,
      Canonical M B.carrier flags n r' ∧
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l' r' p' q' new ∧
      (∀ t, M.mem t N → M.app depth t = level → M.app new t = B.id) ∧
      (∀ t, M.mem t N → M.mem level (M.app depth t) → M.app new t = M.app val t) := by
  classical
  obtain ⟨len,A,ro,D⟩ := sorted_depth_roster hn levelnz start.tree start.balance.geometry
  obtain ⟨active,rights,count,plan,AP⟩ := concrete_depth_action_plan hn levelnz start.tree D
  obtain ⟨Box,box,decode⟩ := flagged_box N U.carrier B.carrier F
  obtain ⟨Good,G⟩ := sweep_good_graph M N Box count B.carrier L.carrier R.carrier U.carrier U.mul U.id
    d e n flags costs space parent depth paths lo hi x U.id plan ro B.id level val
  let initial := PackState M l r p q val
  have initialBox : M.mem initial Box := box _ _ _ _ _
    start.leftWord start.rightWord start.leftScan.map start.rightScan.map start.tree.valueMap canonical
  have good0 : M.atPair Good M.empty initial := (G.2 _ _ (collapse_zero_bound AP.internal.length) initialBox).mpr
    ⟨l,r,p,q,val,(raw_pack_state_iff).mpr rfl,(raw_slim_state_iff hn rfl F C IB.sub).mpr start,
      fun j _ _ bad => (M.laws.empty_spec j bad).elim,fun _ _ _ _ _ _ eq => eq⟩
  have nodeSub : M.sub A N := fun node ha => ((D.levelSet _).mp ha).1
  have idEq : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
  have serial (i state : M.obj) (ii : M.mem i count) (st : M.mem state Box) (hg : M.atPair Good i state) :
      ∃ newState, M.mem newState Box ∧ M.atPair Good (M.succ i) newState := by
    have iTop : M.mem i (M.succ count) := (M.mem_succ _ _).mpr (.inl ii)
    have nxt := budget_succ_in_prefix AP.internal.length ii
    obtain ⟨l0,r0,p0,q0,v0,packed,rs,done,deep⟩ := (G.2 _ _ iTop st).mp hg
    have old := (raw_slim_state_iff hn rfl F C IB.sub).mp rs
    have flags0 := decode state _ _ _ _ _ st packed old.rightWord
    let j := M.app plan i
    let node := M.app ro j
    have ja := (AP.internal.map.2 _ ii).1
    have jl := AP.subset j ja
    have nt := (D.levelSet node).mp (D.map.2 _ jl).1
    have nr : node ≠ M.empty := fun h =>
      levelnz (nt.2.symm.trans ((congrArg (M.app depth) h).trans old.tree.parentCode.depthRoot))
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
    obtain ⟨l1,r1,p1,q1,v1,fresh,flags1,read,used⟩ := flagged_move IB IL IR baseL baseR DL DR hn nt.1 old flags0 cn cnz dir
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
      fresh.leftWord fresh.rightWord fresh.leftScan.map fresh.rightScan.map fresh.tree.valueMap flags1
    have newGood := (G.2 _ _ nxt memResult).mpr ⟨l1,r1,p1,q1,v1,raw_pack_state_iff.mpr rfl,
      (raw_slim_state_iff hn rfl F C IB.sub).mpr fresh,newDone,newDeep⟩
    exact ⟨result,memResult,newGood⟩
  obtain ⟨_,atBox,lastGood⟩ := serial_end AP.internal.length initialBox good0 serial
  have cTop : M.mem count (M.succ count) := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨l',r',p',q',new,packed,H,Dn,De⟩ := (G.2 _ _ cTop atBox).mp lastGood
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
  exact ⟨l',r',p',q',new,decode _ _ _ _ _ _ atBox packed actual.rightWord,actual,all,
    (raw_deeper_keeps_iff actual.tree.parentCode.depthMap start.tree.valueMap actual.tree.valueMap).mp De⟩
end IU16410.DouchaMixed
