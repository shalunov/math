import DouchaDescendingStateGraph16410

/-! Slim normalization on the actual fixed internal tree by descending
through its model-finite set of occurring positive depths. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 54000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

/-- Slutsky's slim-tree step on these precise two factors and original
multipliable tape. This does not assert simple rows, non-shortening,
or any separation/host theorem. -/
theorem execute_descending_depths {B L R U : GroupCode M}
    {k f g d e n flags costs Q N space parent depth paths lo hi x l r p q val : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (F : M.Map flags n M.two) (C : M.Map costs n Q)
    (start : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l r p q val) :
    ∃ levels count order Box Good Keys Edge history l' r' p' q' new,
      DescendingDepths M N depth levels count order ∧
      M.Rel (M.succ count) Box Good (fun i s =>
        RawDescendingGood M B.carrier L.carrier R.carrier U.carrier U.mul U.id M.omega M.empty
          d e n (M.succ n) flags costs N space parent depth paths lo hi x U.id order B.id i s) ∧
      M.Product count Box Keys ∧ M.Rel Keys Box Edge (RawDepthEdge M N depth order B.id) ∧
      SweepRun M Box Good Edge (PackState M l r p q val) count history ∧
      M.app history count = PackState M l' r' p' q' new ∧
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l' r' p' q' new ∧
      (∀ t, M.mem t N → M.app new t = B.id) := by
  classical
  obtain ⟨levels,count,order,D⟩ := descending_depth_roster start.tree.parentCode
  obtain ⟨Box,box⟩ := sweep_state_box M n N U.carrier B.carrier
  obtain ⟨Good,G⟩ := descending_good_graph M N Box count B.carrier L.carrier R.carrier U.carrier U.mul U.id
    d e n flags costs space parent depth paths lo hi x U.id order B.id
  obtain ⟨Keys,Edge,K,E⟩ := descending_edge_graph M N depth order B.id count Box
  let initial := PackState M l r p q val
  have initialBox : M.mem initial Box := box _ _ _ _ _
    start.leftWord start.rightWord start.leftScan.map start.rightScan.map start.tree.valueMap
  have good0 : M.atPair Good M.empty initial := (G.2 _ _ (collapse_zero_bound D.map.length) initialBox).mpr
    ⟨l,r,p,q,val,(raw_pack_state_iff).mpr rfl,(raw_slim_state_iff hn rfl F C IB.sub).mpr start,
      fun j _ _ bad => (M.laws.empty_spec j bad).elim⟩
  have serial (i state : M.obj) (ii : M.mem i count) (st : M.mem state Box) (hg : M.atPair Good i state) :
      ∃ newState, M.mem newState Box ∧ M.atPair Good (M.succ i) newState ∧ IndexedMove M Edge i state newState := by
    have iTop : M.mem i (M.succ count) := (M.mem_succ _ _).mpr (.inl ii)
    have nxt := budget_succ_in_prefix D.map.length ii
    obtain ⟨l0,r0,p0,q0,v0,pack,rs,done⟩ := (G.2 _ _ iTop st).mp hg
    have old := (raw_slim_state_iff hn rfl F C IB.sub).mp rs
    let lev := M.app order i
    have levNZ : lev ≠ M.empty := ((D.exactSet _).mp (D.map.map.2 _ ii).1).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l1,r1,p1,q1,v1,_,_,_,_,_,_,_,fresh,normal,deeper⟩ :=
      execute_one_depth (level:=lev) IB IL IR baseL baseR DL DR hn levNZ F C old
    have iSub : M.sub i count := M.omega_ord.2.1 _ D.map.length _ ii
    have nxtSub : M.sub (M.succ i) count :=
      fun j h => ((M.mem_succ _ _).mp h).elim (iSub j) (fun e => e.symm ▸ ii)
    have past := (raw_levels_done_iff old.tree.parentCode.depthMap D.map.map old.tree.valueMap iSub).mp done
    have keep : RawLevelsDone M N depth order v1 B.id (M.succ i) := by
      apply (raw_levels_done_iff old.tree.parentCode.depthMap D.map.map fresh.tree.valueMap nxtSub).mpr
      intro j ji t tn levEq
      rcases (M.mem_succ _ _).mp ji with prior|eq
      · have deeperLevel := (D.descending j i (iSub _ prior) ii).mp prior
        exact (deeper t tn (levEq.symm ▸ deeperLevel)).trans (past j prior _ tn levEq)
      · exact normal _ tn (levEq.trans (congrArg (M.app order) eq))
    let result := PackState M l1 r1 p1 q1 v1
    have memResult : M.mem result Box := box _ _ _ _ _
      fresh.leftWord fresh.rightWord fresh.leftScan.map fresh.rightScan.map fresh.tree.valueMap
    have newGood := (G.2 _ _ nxt memResult).mpr
      ⟨l1,r1,p1,q1,v1,raw_pack_state_iff.mpr rfl,(raw_slim_state_iff hn rfl F C IB.sub).mpr fresh,keep⟩
    have update : RawDepthUpdate M N depth lev v0 v1 B.id := by
      refine ⟨fun t tn tl => ?_,(raw_deeper_keeps_iff old.tree.parentCode.depthMap old.tree.valueMap
        fresh.tree.valueMap).mpr deeper⟩
      exact normal t tn (map_at old.tree.parentCode.depthMap tl) ▸ (fresh.tree.valueMap.2 _ tn).2
    have key := (K _).mpr ⟨i,state,ii,st,rfl⟩
    exact ⟨result,memResult,newGood,_,rfl,(E.2 _ _ key memResult).mpr
      ⟨i,state,l0,r0,p0,q0,v0,l1,r1,p1,q1,v1,lev,rfl,pack,raw_pack_state_iff.mpr rfl,
        (D.map.map.2 _ ii).2,update⟩⟩
  obtain ⟨history,Run⟩ := internal_serial_sweep_run D.map.length initialBox good0 serial
  have cTop : M.mem count (M.succ count) := (M.mem_succ _ _).mpr (.inr rfl)
  have atBox := (Run.map.2 _ cTop).1
  obtain ⟨l',r',p',q',new,pack,rs,done⟩ := (G.2 _ _ cTop atBox).mp (Run.stays _ cTop)
  have actual := (raw_slim_state_iff hn rfl F C IB.sub).mp rs
  have Done := (raw_levels_done_iff actual.tree.parentCode.depthMap D.map.map actual.tree.valueMap
    (fun _ h => h)).mp done
  have idEq : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
  have zeroValue : M.app new M.empty = B.id := by
    have tn := actual.tree.parentCode.root
    have u := IB.sub _ (actual.tree.valueMap.2 _ tn).1
    have eq := actual.tree.product _ tn
    rw [actual.tree.rootLo,actual.tree.rootHi,actual.rightValue,actual.rightScan.start] at eq
    exact (((U.unit_law _ u).1).symm.trans eq).trans idEq.symm
  have normalized (t : M.obj) (tn : M.mem t N) : M.app new t = B.id := by
    by_cases depthNZ : M.app depth t = M.empty
    · exact (zero_depth_is_root actual.tree.parentCode tn depthNZ).symm ▸ zeroValue
    · have lev := (D.exactSet _).mpr ⟨depthNZ,t,tn,rfl⟩
      obtain ⟨i,ii,eq⟩ := D.map.onto _ lev
      exact Done i ii t tn eq.symm
  exact ⟨levels,count,order,Box,Good,Keys,Edge,history,l',r',p',q',new,D,G,K,E,Run,
    raw_pack_state_iff.mp pack,actual,normalized⟩

end IU16410.DouchaMixed

