import DouchaPivotStateBox16410

/-! Materialize the actual Good relation on the finite node-stage
ordinal and bounded mutable-state set. This does not assert seriality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 103000000
set_option maxRecDepth 25000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem pivot_raw_stage_graph (M : ZFCModel.{0})
    (Box B L R A mul id ib d e n Q N space parent depth paths lo hi val x y l p : M.obj) :
    ∃ Good, M.Rel (M.succ N) Box Good (fun i s => RawPivotStage M B L R A mul id ib M.omega M.empty M.one
      d e n (M.succ n) Q N space parent depth paths lo hi val x y l p i s) := by
  let env := push B (push L (push R (push A (push mul (push id (push ib (push M.omega (push M.empty (push M.one (push d (push e (push n (push (M.succ n) (push Q (push N (push space (push parent (push depth (push paths (push lo (push hi (push val (push x (push y (push l (M.env p))))))))))))))))))))))))))
  exact M.relate (M.succ N) Box env (fun s => RawPivotStage M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17) (s 18) (s 19) (s 20) (s 21) (s 22) (s 23) (s 24) (s 25) (s 26) (s 27) (s 28) (s 0) (s 1))
    (dRawPivotStage M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 0 1)

structure PivotGoodGraph (M : ZFCModel.{0}) (B L R U : GroupCode M)
    (d e n Q N space parent depth paths lo hi val x y l p Box Good : M.obj) : Prop where
  box : PivotBox M n (M.succ n) U.carrier Q Box
  graph : M.Rel (M.succ N) Box Good (fun i s =>
    RawPivotStage M B.carrier L.carrier R.carrier U.carrier U.mul U.id B.id M.omega M.empty M.one
      d e n (M.succ n) Q N space parent depth paths lo hi val x y l p i s)

theorem pivot_good_graph_exists (B L R U : GroupCode M)
    (d e n Q N space parent depth paths lo hi val x y l p : M.obj) :
    ∃ Box Good, PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good := by
  obtain ⟨Box,H⟩ := pivot_box_exists M n (M.succ n) U.carrier Q
  obtain ⟨G,Gh⟩ := pivot_raw_stage_graph M Box B.carrier L.carrier R.carrier U.carrier U.mul U.id B.id
    d e n Q N space parent depth paths lo hi val x y l p
  exact ⟨Box,G,H,Gh⟩

theorem PivotGoodGraph.publish_readback {B L R U : GroupCode M}
    {d e n Q N space parent depth paths lo hi val x y l p Box Good stage r q costs totals : M.obj}
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (hn : M.mem n M.omega) (base : M.sub B.carrier U.carrier) (ht : M.mem stage (M.succ N)) :
    M.atPair Good stage (PackPivot M r q costs totals) ↔
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals ∧
      (∀ v, M.mem v N → ¬M.mem v stage → LocalSimpleAt M B.carrier U.id r N depth paths lo hi v) := by
  constructor
  · intro edge
    obtain ⟨i,s,_,hS,e⟩ := H.graph.1 _ edge
    obtain ⟨_,rfl⟩ := ordered_inj e
    exact (raw_pivot_stage_iff hn rfl base).mp ((H.graph.2 _ _ ht hS).mp edge)
  · rintro ⟨S,future⟩
    exact (H.graph.2 _ _ ht (H.box.covers S.rightWord S.rightScan.map S.costMap S.budget.graph)).mpr
      ((raw_pivot_stage_iff hn rfl base).mpr ⟨S,future⟩)

theorem PivotGoodGraph.initial {B L R U : GroupCode M}
    {d e n Q N space parent depth paths lo hi val x y l p Box Good r q costs totals : M.obj}
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (hn : M.mem n M.omega) (base : M.sub B.carrier U.carrier)
    (S : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier → M.app r i = U.id) :
    M.atPair Good M.empty (PackPivot M r q costs totals) := by
  apply (H.publish_readback hn base (collapse_zero_bound S.tree.parentCode.nodeCount)).mpr
  exact ⟨S,fun v vN _ j rs jB => simple j (insertion_residue_row hn S.tree vN rs) jB⟩

theorem PivotGoodGraph.read_successor {B L R U : GroupCode M}
    {d e n Q N space parent depth paths lo hi val x y l r p costs old stage pat ps charge totals Box Good q : M.obj}
    {bound : Radius M}
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (hn : M.mem n M.omega) (base : M.sub B.carrier U.carrier)
    (stageN : M.mem stage N) (before : M.atPair Good stage (PackPivot M r q costs old))
    (V : NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
      x y l r p costs old stage pat ps charge totals bound) :
    M.atPair Good (M.succ stage) (PackPivot M pat ps charge totals) := by
  have nW := V.state.tree.parentCode.nodeCount
  have old := (H.publish_readback hn base ((M.mem_succ _ _).mpr (.inl stageN))).mp before
  apply (H.publish_readback hn base (budget_succ_in_prefix nW stageN)).mpr
  exact ⟨V.state,(raw_future_simple_iff hn V.state.tree V.state.rightWord).mp
    (successor_raw_future_simple hn V old.2)⟩

end IU16410.DouchaMixed
