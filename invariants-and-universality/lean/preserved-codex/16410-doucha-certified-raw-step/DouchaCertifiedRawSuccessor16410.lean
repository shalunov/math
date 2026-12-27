import DouchaRawPivotStep16410
import DouchaProgressiveReserve16410
import DouchaNarrowCertifiedAdvance16410

/-! Publish one genuine selected successor of a supplied boxed state,
using the single certified splice. No inactive-row branch or serial
recursion is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 110000000
set_option maxRecDepth 25000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem pivot_cap_read_terminal {caps stage dom Q n totals : M.obj} {r : Radius M}
    (C : M.Map caps dom Q) (cap : M.app caps stage = M.ordered r.num r.den)
    (bound : RawAtPivotCap M caps stage M.omega M.empty M.one n totals) :
    Terminal M M.omega M.empty M.one n totals r.num r.den := by
  obtain ⟨a,b,code,eq,edge,_,h⟩ := bound
  obtain ⟨ea,eb⟩ := ordered_inj (cap.symm.trans ((map_at C edge).trans eq))
  rwa [ea,eb]

theorem radius_le_of_same_terminal_code {r s top : Radius M}
    (code : M.ordered r.num r.den = M.ordered s.num s.den) (h : s.le top) : r.le top := by
  obtain ⟨ea,eb⟩ := ordered_inj code
  apply (compare_iff r top).mp
  rw [ea,eb]
  exact (compare_iff s top).mpr h

/-- Revalidate the actual end bound before making a marked successor.
The original right seed is read on the unprocessed residue only. -/
theorem certified_selected_raw_successor {B L R F U : GroupCode M}
    {f g d e df Q n N space parent depth paths lo hi val x y l p Box Good seed caps
      r q costs old stage marks A m ranks l' r' c p' q' os i : M.obj}
    {initial ceiling : Radius M}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F df) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (sN : M.mem stage N) (im : M.mem i m)
    (H : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p Box Good)
    (before : M.atPair Good stage (PackPivot M r q costs old))
    (seedMap : M.Map seed n U.carrier)
    (futureSeed : ∀ v, M.mem v N → ¬M.mem v stage → ∀ j,
      NodeResidue M N depth paths lo hi v j → M.app r j = M.app seed j)
    (processed : ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi stage marks)
    (reserve : ProgressiveReserve M Q N caps initial ceiling)
    (oldCap : RawAtPivotCap M caps stage M.omega M.empty M.one n old)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r stage A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' os) :
    ∃ pivot pat ps charge totals marks',
      M.mem (PackPivot M pat ps charge totals) Box ∧
      M.atPair Good (M.succ stage) (PackPivot M pat ps charge totals) ∧
      CertifiedSpliceRows M n A (M.app ranks i) l r costs pat charge pivot ∧
      RawSelectedPivotStep M seed l U.id M.omega M.empty M.one N depth paths lo hi n caps stage
        (M.app ranks i) pivot (PackPivot M r q costs old) (PackPivot M pat ps charge totals) ∧
      ProcessedPivotMarks M seed l pat U.id M.empty n N depth paths lo hi (M.succ stage) marks' ∧
      M.atPair marks' stage (M.app ranks i) ∧
      (∀ v, M.mem v stage → ∀ j, NodeResidue M N depth paths lo hi v j →
        M.app pat j = M.app r j ∧ M.app charge j = M.app costs j) ∧
      (∀ v, M.mem v N → ¬M.mem v (M.succ stage) → ∀ j,
        NodeResidue M N depth paths lo hi v j → M.app pat j = M.app seed j) := by
  have sTop : M.mem stage (M.succ N) := (M.mem_succ _ _).mpr (.inl sN)
  obtain ⟨M0,future⟩ := (H.publish_readback hn IB.sub sTop).mp before
  have nextTop := budget_succ_in_prefix M0.tree.parentCode.nodeCount sN
  have self := not_self M stage
  obtain ⟨cap,next,readCap,readNext,capLe,capLt⟩ := reserve.step stage sN
  have terminal := pivot_cap_read_terminal reserve.map readCap oldCap
  have iA : M.mem (M.app ranks i) A := (bank.rank.map.2 _ im).1
  obtain ⟨inRow,rowRes,nz⟩ := (bank.read _).mp iA
  obtain ⟨rOld,readOld,leOld⟩ := positive_terminal_radius (nonempty_set inRow) M0.budget terminal
  obtain ⟨pivot,r0,sel,r0Code,_,advance⟩ :=
    narrow_selected_certified_advance IB IF Metric Qprod hn sN im M0 (future stage sN self) overlap side bank S
  have r0Le := radius_le_of_same_terminal_code (r0Code.symm.trans readOld) leOld
  have r0Next := exact_radius_compare_trans r0Le capLe
  have back : ¬next.le r0 := fun h => capLt (exact_radius_compare_trans h r0Le)
  obtain ⟨eps,top,selTop,new,ns,active,newS,cur,pat,ps,corr,charge,totals,M1,PC,P,C,Rows,BT,slA,slS,ale⟩ :=
    advance next r0Next back
  have same (v : M.obj) (vN : M.mem v N) (ne : v ≠ stage) (j : M.obj)
      (rs : NodeResidue M N depth paths lo hi v j) : M.app pat j = M.app r j ∧ M.app charge j = M.app costs j := by
    have jn := insertion_residue_row hn M0.tree vN rs
    exact Rows.unselected j jn (fun hit => ne (selected_row_unique_residue M0.geometry bank sN vN hit rs).symm)
  have prior (v : M.obj) (vstage : M.mem v stage) (j : M.obj)
      (rs : NodeResidue M N depth paths lo hi v j) : M.app pat j = M.app r j ∧ M.app charge j = M.app costs j :=
    same v (M.omega_ord.2.1 _ M0.tree.parentCode.nodeCount _ sN _ vstage)
      (fun eq => self (eq ▸ vstage)) j rs
  have stillSimple (v : M.obj) (vN : M.mem v N) (vf : ¬M.mem v (M.succ stage)) :
      LocalSimpleAt M B.carrier U.id pat N depth paths lo hi v := by
    intro j rs base'
    have unchanged := (same v vN (fun eq => vf ((M.mem_succ _ _).mpr (.inr eq))) j rs).1
    exact unchanged.trans (future v vN (fun h => vf ((M.mem_succ _ _).mpr (.inl h))) j rs (unchanged ▸ base'))
  have mark : RawMarkedPivotNode M seed l pat U.id M.empty N depth paths lo hi stage (M.app ranks i) := by
    apply (raw_marked_pivot_node_iff hn sN M0.tree seedMap M0.leftWord M1.rightWord).mpr
    intro j rs seedNz notMark
    have oldNz : M.app r j ≠ U.id := fun eq => seedNz ((futureSeed stage sN self j rs).symm.trans eq)
    have jn := insertion_residue_row hn M0.tree sN rs
    exact Rows.otherSelected j jn ((bank.read j).mpr ⟨jn,rs,oldNz⟩) notMark
  obtain ⟨outMarks,cert,marked⟩ := processed_pivot_marks_succ hn sN M0.tree seedMap M0.leftWord M0.rightWord
    M1.rightWord processed (fun v hv j rs => (prior v hv j rs).1)
    ((M.mem_succ _ _).mpr (.inl Rows.chosenIn)) mark
  have seedNZ : ¬M.atPair seed (M.app ranks i) U.id :=
    fun h => nz ((futureSeed stage sN self _ rowRes).trans (map_at seedMap h))
  have outCap := raw_at_pivot_cap_of_terminal reserve.map nextTop readNext BT.terminal
  have edge : RawSelectedPivotStep M seed l U.id M.omega M.empty M.one N depth paths lo hi n caps stage
      (M.app ranks i) pivot (PackPivot M r q costs old) (PackPivot M pat ps charge totals) :=
    ⟨r,q,costs,old,pat,ps,charge,totals,M.succ stage,raw_pack_pivot_iff.mpr rfl,raw_pack_pivot_iff.mpr rfl,
      rfl,sN,Rows.chosenIn,(raw_residue_iff U M0.tree sN).mpr rowRes,seedNZ,
      Rows.atPivot ▸ (M1.rightWord.2 _ Rows.chosenIn).2,mark,
      (raw_other_pivot_reads_iff hn M0.tree M0.rightWord M1.rightWord M0.costMap M1.costMap).mpr same,oldCap,outCap⟩
  exact ⟨pivot,pat,ps,charge,totals,outMarks,
    H.box.covers M1.rightWord M1.rightScan.map M1.costMap M1.budget.graph,
    (H.publish_readback hn IB.sub nextTop).mpr ⟨M1,stillSimple⟩,Rows,edge,cert,marked,prior,
    fun v vN vf j rs => (same v vN (fun eq => vf ((M.mem_succ _ _).mpr (.inr eq))) j rs).1.trans
      (futureSeed v vN (fun h => vf ((M.mem_succ _ _).mpr (.inl h))) j rs)⟩

end IU16410.DouchaMixed
