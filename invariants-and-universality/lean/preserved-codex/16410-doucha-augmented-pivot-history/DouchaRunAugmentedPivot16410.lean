import DouchaInitialAugmentedPivot16410
import DouchaInternalSweepHistory16410

/-! Execute the actual model-finite sweep using the original indexed
serial-history theorem. This keeps the exact state and marks at every
stage and asserts no word norm or theory-level consequence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 115000000
set_option maxRecDepth 27500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem execute_augmented_pivot_history {B L R U : GroupCode M}
    {f g h d e Q n N space parent depth paths lo hi val x y l seed p q costs totals caps : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega)
    (start : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l seed p q costs totals)
    (simple : ∀ j, M.mem j n → M.mem (M.app seed j) B.carrier → M.app seed j = U.id)
    (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (old : Terminal M M.omega M.empty M.one n totals initial.num initial.den)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier) :
    ∃ CoreBox CoreGood Box Good Keys Edge history,
      PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood ∧
      AugmentedPivotGoodGraph M CoreBox CoreGood seed l U.id n N depth paths lo hi caps Box Good ∧
      IndexedAugmentedPivotGraph M Box Good seed l U.id N depth paths lo hi n caps Keys Edge ∧
      SweepRun M Box Good Edge (PackAugmentedPivot M seed q costs totals M.empty) N history := by
  obtain ⟨CoreBox,CoreGood,Core⟩ := pivot_good_graph_exists B L R U
    d e n Q N space parent depth paths lo hi val x y l p
  obtain ⟨Box,Good,G⟩ :=
    augmented_pivot_good_graph_exists M CoreBox CoreGood seed l U.id n N depth paths lo hi caps
  obtain ⟨Keys,Edge,E⟩ := indexed_augmented_pivot_graph_exists M Box Good seed l U.id N depth paths lo hi n caps
  obtain ⟨first,good0⟩ := augmented_pivot_initial hn IB.sub Core G start simple reserve old
  obtain ⟨history,Run⟩ := internal_serial_sweep_run start.tree.parentCode.nodeCount first good0
    (fun i state hi _ good => by
      obtain ⟨out,mem,after,edge⟩ :=
        augmented_pivot_stage_serial IB IL IR DL DR Qprod hn Core G E start.rightWord reserve overlap i hi state good
      exact ⟨out,mem,after,_,rfl,edge⟩)
  exact ⟨CoreBox,CoreGood,Box,Good,Keys,Edge,history,Core,G,E,Run⟩

/-- This variant actually constructs the reserve from the required
strict slack on the exact original positive budget. -/
theorem execute_augmented_pivot_history_of_slack {B L R U : GroupCode M}
    {f g h d e Q n N space parent depth paths lo hi val x y l seed p q costs totals : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (n0 : n ≠ M.empty)
    (start : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l seed p q costs totals)
    (simple : ∀ j, M.mem j n → M.mem (M.app seed j) B.carrier → M.app seed j = U.id)
    (code : M.app totals n = M.ordered initial.num initial.den)
    (le : initial.le ceiling) (strict : ¬ceiling.le initial)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier) :
    ∃ caps CoreBox CoreGood Box Good Keys Edge history,
      ProgressiveReserve M Q N caps initial ceiling ∧
      PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood ∧
      AugmentedPivotGoodGraph M CoreBox CoreGood seed l U.id n N depth paths lo hi caps Box Good ∧
      IndexedAugmentedPivotGraph M Box Good seed l U.id N depth paths lo hi n caps Keys Edge ∧
      SweepRun M Box Good Edge (PackAugmentedPivot M seed q costs totals M.empty) N history := by
  obtain ⟨caps,R⟩ := progressive_reserve_exists Qprod start.tree.parentCode.nodeCount le strict
  obtain ⟨CoreBox,CoreGood,Box,Good,Keys,Edge,history,Core,G,E,Run⟩ :=
    execute_augmented_pivot_history IB IL IR DL DR Qprod hn start simple R
      (budget_terminal_at_own_radius n0 start.budget code) overlap
  exact ⟨caps,CoreBox,CoreGood,Box,Good,Keys,Edge,history,R,Core,G,E,Run⟩

/-- Literal projection of every internal stage of this history. -/
theorem augmented_pivot_history_stage {B L R U : GroupCode M}
    {d e Q n N space parent depth paths lo hi val x y l p seed caps
      CoreBox CoreGood Box Good Edge first history i : M.obj}
    (hn : M.mem n M.omega) (iN : M.mem i (M.succ N)) (base : M.sub B.carrier U.carrier)
    (Core : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood)
    (G : AugmentedPivotGoodGraph M CoreBox CoreGood seed l U.id n N depth paths lo hi caps Box Good)
    (Run : SweepRun M Box Good Edge first N history) (seedMap : M.Map seed n U.carrier) :
    ∃ r q c t marks, M.app history i = PackAugmentedPivot M r q c t marks ∧
      PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q c t ∧
      ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi i marks ∧
      RawAtPivotCap M caps i M.omega M.empty M.one n t ∧
      (∀ v, M.mem v N → ¬M.mem v i → LocalSimpleAt M B.carrier U.id r N depth paths lo hi v) ∧
      (∀ v, M.mem v N → ¬M.mem v i → ∀ j, NodeResidue M N depth paths lo hi v j →
        M.app r j = M.app seed j) := by
  have atI := Run.stays i iN
  obtain ⟨r,q,c,t,marks,read⟩ := G.decode_shape atI
  have atPack := read ▸ atI
  obtain ⟨_,cg,C,seedAt,cap⟩ := G.read_pack atPack
  obtain ⟨S,simple⟩ := (Core.publish_readback hn base iN).mp cg
  exact ⟨r,q,c,t,marks,read,S,C,cap,simple,(raw_future_pivot_seed_iff hn S.tree seedMap S.rightWord).mp seedAt⟩

/-- Read the very same indexed adjacency recorded in the model map. -/
theorem augmented_pivot_history_edge
    {seed l id n N depth paths lo hi caps Box Good Keys Edge first history i : M.obj}
    (Nw : M.mem N M.omega) (iN : M.mem i N)
    (G : IndexedAugmentedPivotGraph M Box Good seed l id N depth paths lo hi n caps Keys Edge)
    (Run : SweepRun M Box Good Edge first N history) :
    RawIndexedAugmentedPivotEdge M Good seed l id M.omega M.empty M.one N depth paths lo hi n caps
      (M.ordered i (M.app history i)) (M.app history (M.succ i)) := by
  have ⟨_,rfl,read⟩ := Run.step i iN
  have memI := (Run.map.2 _ ((M.mem_succ _ _).mpr (.inl iN))).1
  have memNext := (Run.map.2 _ (budget_succ_in_prefix Nw iN)).1
  exact (G.graph.2 _ _ ((G.keys _).mpr ⟨i,_,iN,memI,rfl⟩) memNext).mp read

end IU16410.DouchaMixed
