import DouchaRawPivotStepGraph16410

/-! The validated inactive case on the same state box. Only the stage
and processed certificate advance; the actual packed state is unchanged. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 100000000
set_option maxRecDepth 24500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawInactivePivotNode (M : ZFCModel.{0})
    (r id z N depth paths lo hi stage : M.obj) : Prop :=
  ∀ j, RawResidue M z N depth paths lo hi stage j → M.atPair r j id

theorem dRawInactivePivotNode (M : ZFCModel.{0})
    (r id z N depth paths lo hi stage : Nat) :
    M.D (fun e => RawInactivePivotNode M (e r) (e id) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e stage)) := by
  unfold RawInactivePivotNode
  exact D.every ((dRawResidue M (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) (stage+1) 0).imp
    (D.atPair M (r+1) 0 (id+1)))

theorem raw_inactive_pivot_node_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val r stage : M.obj}
    (hn : M.mem n M.omega) (sN : M.mem stage N)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (R : M.Map r n U.carrier) :
    RawInactivePivotNode M r U.id M.empty N depth paths lo hi stage ↔
      ∀ j, NodeResidue M N depth paths lo hi stage j → M.app r j = U.id := by
  constructor
  · intro H j hj
    exact map_at R (H j ((raw_residue_iff U T sN).mpr hj))
  · intro H j hj
    have h := (raw_residue_iff U T sN).mp hj
    exact H j h ▸ (R.2 _ (insertion_residue_row hn T sN h)).2

theorem inactive_seed_marks_all {seed l r id z N depth paths lo hi stage k : M.obj} {n A : M.obj}
    (S : M.Map seed n A) (inactive : RawInactivePivotNode M seed id z N depth paths lo hi stage) :
    RawMarkedPivotNode M seed l r id z N depth paths lo hi stage k := by
  intro j a b hit ra ne _
  exact (ne ((map_at S ra).symm.trans (map_at S (inactive j hit)))).elim

theorem terminal_at_larger_radius {n totals : M.obj} {old new : Radius M}
    (le : old.le new) (h : Terminal M M.omega M.empty M.one n totals old.num old.den) :
    Terminal M M.omega M.empty M.one n totals new.num new.den := by
  rcases h with zero|⟨nz,a,b,c,eq,edge,valid,cmp⟩
  · exact .inl zero
  · let r : Radius M := ⟨a,b,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩
    have h1 := exact_radius_compare_trans ((compare_iff r old).mp cmp) le
    exact .inr ⟨nz,a,b,c,eq,edge,valid,(compare_iff r new).mpr h1⟩

def RawInactivePivotStep (M : ZFCModel.{0})
    (seed id omega z one N depth paths lo hi n caps stage before after : M.obj) : Prop :=
  ∃ r q costs totals next,
    RawPackPivot M before r q costs totals ∧ before = after ∧ M.mem stage N ∧ next = M.succ stage ∧
    RawInactivePivotNode M r id z N depth paths lo hi stage ∧
    RawInactivePivotNode M seed id z N depth paths lo hi stage ∧
    RawAtPivotCap M caps stage omega z one n totals ∧ RawAtPivotCap M caps next omega z one n totals

theorem dRawInactivePivotStep (M : ZFCModel.{0})
    (seed id omega z one N depth paths lo hi n caps stage before after : Nat) :
    M.D (fun e => RawInactivePivotStep M (e seed) (e id) (e omega) (e z) (e one) (e N) (e depth)
      (e paths) (e lo) (e hi) (e n) (e caps) (e stage) (e before) (e after)) := by
  unfold RawInactivePivotStep
  iterate 5 apply D.some
  apply D.both (dRawPackPivot M (before+5) 4 3 2 1)
  apply D.both (D.equal M (before+5) (after+5))
  apply D.both (D.atom M (stage+5) (N+5))
  apply D.both (D.succEq M 0 (stage+5))
  apply D.both (dRawInactivePivotNode M 4 (id+5) (z+5) (N+5) (depth+5) (paths+5) (lo+5) (hi+5) (stage+5))
  apply D.both (dRawInactivePivotNode M (seed+5) (id+5) (z+5) (N+5) (depth+5) (paths+5) (lo+5) (hi+5) (stage+5))
  exact (dRawAtPivotCap M (caps+5) (stage+5) (omega+5) (z+5) (one+5) (n+5) 1).both
    (dRawAtPivotCap M (caps+5) 0 (omega+5) (z+5) (one+5) (n+5) 1)

theorem raw_inactive_pivot_edge_graph (M : ZFCModel.{0})
    (Box seed id N depth paths lo hi n caps stage : M.obj) :
    ∃ E, M.Rel Box Box E (fun before after => RawInactivePivotStep M seed id M.omega M.empty M.one
      N depth paths lo hi n caps stage before after) := by
  let env := push seed (push id (push M.omega (push M.empty (push M.one (push N (push depth (push paths (push lo (push hi (push n (push caps (M.env stage))))))))))))
  exact M.relate Box Box env (fun s => RawInactivePivotStep M (s 2) (s 3) (s 4) (s 5) (s 6)
    (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 0) (s 1))
    (dRawInactivePivotStep M 5 6 7 8 9 10 11 12 13 14 15 16 17 0 1)

theorem certified_inactive_raw_successor {B L R U : GroupCode M}
    {d e Q n N space parent depth paths lo hi val x y l p Box Good seed caps r q costs totals stage marks : M.obj}
    {initial ceiling : Radius M}
    (base : M.sub B.carrier U.carrier)
    (hn : M.mem n M.omega) (sN : M.mem stage N)
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (before : M.atPair Good stage (PackPivot M r q costs totals))
    (seedMap : M.Map seed n U.carrier)
    (futureSeed : ∀ v, M.mem v N → ¬M.mem v stage → ∀ j,
      NodeResidue M N depth paths lo hi v j → M.app r j = M.app seed j)
    (processed : ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi stage marks)
    (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (oldCap : RawAtPivotCap M caps stage M.omega M.empty M.one n totals)
    (inactive : RawInactivePivotNode M r U.id M.empty N depth paths lo hi stage) :
    ∃ marks',
      M.mem (PackPivot M r q costs totals) Box ∧
      M.atPair Good (M.succ stage) (PackPivot M r q costs totals) ∧
      RawInactivePivotStep M seed U.id M.omega M.empty M.one N depth paths lo hi n caps stage
        (PackPivot M r q costs totals) (PackPivot M r q costs totals) ∧
      ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi (M.succ stage) marks' ∧
      M.atPair marks' stage n ∧
      (∀ v, M.mem v N → ¬M.mem v (M.succ stage) → ∀ j,
        NodeResidue M N depth paths lo hi v j → M.app r j = M.app seed j) := by
  have sTop : M.mem stage (M.succ N) := (M.mem_succ _ _).mpr (.inl sN)
  obtain ⟨M0,future⟩ := (H.publish_readback hn base sTop).mp before
  have nextTop := budget_succ_in_prefix M0.tree.parentCode.nodeCount sN
  obtain ⟨old,next,readOld,readNext,le,_⟩ := reserve.step stage sN
  have outCap := raw_at_pivot_cap_of_terminal reserve.map nextTop readNext
    (terminal_at_larger_radius le (pivot_cap_read_terminal reserve.map readOld oldCap))
  have seedInactive : RawInactivePivotNode M seed U.id M.empty N depth paths lo hi stage := by
    apply (raw_inactive_pivot_node_iff hn sN M0.tree seedMap).mpr
    intro j rs
    exact (futureSeed stage sN (not_self M stage) j rs).symm.trans
      ((raw_inactive_pivot_node_iff hn sN M0.tree M0.rightWord).mp inactive j rs)
  obtain ⟨outMarks,cert,marked⟩ := processed_pivot_marks_succ hn sN M0.tree seedMap M0.leftWord M0.rightWord
    M0.rightWord processed (fun _ _ _ _ => rfl) ((M.mem_succ _ _).mpr (.inr rfl))
    (inactive_seed_marks_all seedMap seedInactive)
  have nextGood := (H.publish_readback hn base nextTop).mpr
    ⟨M0,fun v vN vf => future v vN (fun h => vf ((M.mem_succ _ _).mpr (.inl h)))⟩
  exact ⟨outMarks,H.box.covers M0.rightWord M0.rightScan.map M0.costMap M0.budget.graph,nextGood,
    ⟨r,q,costs,totals,M.succ stage,raw_pack_pivot_iff.mpr rfl,rfl,sN,rfl,inactive,seedInactive,oldCap,outCap⟩,
    cert,marked,fun v vN vf => futureSeed v vN (fun h => vf ((M.mem_succ _ _).mpr (.inl h)))⟩

end IU16410.DouchaMixed
