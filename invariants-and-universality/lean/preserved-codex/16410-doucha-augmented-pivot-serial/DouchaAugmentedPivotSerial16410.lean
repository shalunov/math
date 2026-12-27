import DouchaAugmentedPivotEdges16410

/-! Genuine stagewise seriality from the checked two-case local
construction, on one augmented state carrier. No history is built. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 115000000
set_option maxRecDepth 27000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem AugmentedPivotGoodGraph.decode_shape
    {CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good stage state : M.obj}
    (H : AugmentedPivotGoodGraph M CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good)
    (edge : M.atPair Good stage state) :
    ∃ r q costs totals marks, state = PackAugmentedPivot M r q costs totals marks := by
  obtain ⟨i,a,hi,ha,e⟩ := H.graph.1 _ edge
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨core,marks,r,q,c,t,h,hp,_,_,_,_⟩ := (H.graph.2 _ _ hi ha).mp edge
  exact ⟨r,q,c,t,marks,h.trans (congrArg (fun w => M.ordered w marks) (raw_pack_pivot_iff.mp hp))⟩

/-- The actual transition out of a decoded augmented state, including
old rows and charges and the later original seed on the same tape. -/
theorem augmented_pivot_advance_pack {B L R U : GroupCode M}
    {f g h d e Q n N space parent depth paths lo hi val x y l p CoreBox CoreGood Box Good Keys Edge
      seed caps stage r q costs totals marks : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (sN : M.mem stage N)
    (Core : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood)
    (G : AugmentedPivotGoodGraph M CoreBox CoreGood seed l U.id n N depth paths lo hi caps Box Good)
    (E : IndexedAugmentedPivotGraph M Box Good seed l U.id N depth paths lo hi n caps Keys Edge)
    (seedMap : M.Map seed n U.carrier) (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (before : M.atPair Good stage (PackAugmentedPivot M r q costs totals marks)) :
    ∃ pat ps charge totals' marks',
      M.mem (PackAugmentedPivot M pat ps charge totals' marks') Box ∧
      M.atPair Good (M.succ stage) (PackAugmentedPivot M pat ps charge totals' marks') ∧
      M.atPair Edge (M.ordered stage (PackAugmentedPivot M r q costs totals marks))
        (PackAugmentedPivot M pat ps charge totals' marks') ∧
      LocalCertifiedPivotOutput M seed l U.id n N depth paths lo hi caps stage CoreBox CoreGood
        r q costs totals pat ps charge totals' marks' := by
  obtain ⟨oldIn,oldGood,processed,suffix,cap⟩ := G.read_pack before
  obtain ⟨M0,_⟩ := (Core.publish_readback hn IB.sub ((M.mem_succ _ _).mpr (.inl sN))).mp oldGood
  have Nw := M0.tree.parentCode.nodeCount
  have nextTop := budget_succ_in_prefix Nw sN
  obtain ⟨pat,ps,charge,totals',marks',next⟩ := local_certified_pivot_total IB IL IR DL DR Qprod hn sN
    Core oldGood seedMap ((raw_future_pivot_seed_iff hn M0.tree seedMap M0.rightWord).mp suffix) processed reserve cap overlap
  obtain ⟨M1,_⟩ := (Core.publish_readback hn IB.sub nextTop).mp next.good
  obtain ⟨newIn,newGood⟩ := G.publish_pack Nw nextTop next.inBox next.good next.processed
    ((raw_future_pivot_seed_iff hn M1.tree seedMap M1.rightWord).mpr next.future) next.cap
  have keyIn := (E.keys _).mpr ⟨stage,_,sN,oldIn,rfl⟩
  have step := (E.graph.2 _ _ keyIn newIn).mpr
    ⟨stage,PackAugmentedPivot M r q costs totals marks,PackPivot M r q costs totals,marks,
      PackPivot M pat ps charge totals',marks',M.succ stage,rfl,rfl,rfl,rfl,before,newGood,
      marked_core_pivot_edge_of_step seedMap next.edge next.processed⟩
  exact ⟨pat,ps,charge,totals',marks',newIn,newGood,step,next⟩

/-- Every actual augmented Good node at an internal stage in N has a
successor in the same box and in the actual materialized edge set. -/
theorem augmented_pivot_stage_serial {B L R U : GroupCode M}
    {f g h d e Q n N space parent depth paths lo hi val x y l p CoreBox CoreGood Box Good Keys Edge
      seed caps : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega)
    (Core : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood)
    (G : AugmentedPivotGoodGraph M CoreBox CoreGood seed l U.id n N depth paths lo hi caps Box Good)
    (E : IndexedAugmentedPivotGraph M Box Good seed l U.id N depth paths lo hi n caps Keys Edge)
    (seedMap : M.Map seed n U.carrier) (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier) :
    ∀ stage, M.mem stage N → ∀ state, M.atPair Good stage state →
      ∃ out, M.mem out Box ∧ M.atPair Good (M.succ stage) out ∧ M.atPair Edge (M.ordered stage state) out := by
  intro stage sN state before
  obtain ⟨r,q,c,t,marks,rfl⟩ := G.decode_shape before
  obtain ⟨pat,ps,charge,t',marks',inBox,after,step,_⟩ :=
    augmented_pivot_advance_pack IB IL IR DL DR Qprod hn sN Core G E seedMap reserve overlap before
  exact ⟨PackAugmentedPivot M pat ps charge t' marks',inBox,after,step⟩

end IU16410.DouchaMixed
