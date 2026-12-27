import DouchaAmbientSpliceBudget16410

/-! Every interval value survives one selected-node ambient correction,
including an unhit child even when both its endpoint scans move. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 84000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem selected_row_inside_class {N depth paths lo hi n r t A m ranks v i : M.obj}
    {U : GroupCode M}
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (tN : M.mem t N) (vN : M.mem v N) (hit : M.mem i A) (iv : InNode M lo hi v i) :
    t = v ∨ ProperAncestor M depth paths t v := by
  have ri := ((bank.read i).mp hit).2.1
  rcases G.laminar t v i tN vN ri.1 iv with eq|anc|other
  · exact .inl eq
  · exact .inr anc
  · exact (ri.2 _ vN other iv).elim

theorem selected_row_unique_residue {N depth paths lo hi n r t A m ranks v i : M.obj}
    {U : GroupCode M}
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (tN : M.mem t N) (vN : M.mem v N) (hit : M.mem i A)
    (iv : NodeResidue M N depth paths lo hi v i) : t = v := by
  rcases selected_row_inside_class G bank tN vN hit iv.1 with eq|anc
  · exact eq
  · exact (iv.2 _ tN anc ((bank.read _).mp hit).2.1.1).elim

theorem node_cuts_order {U : GroupCode M} {B n q N space parent depth paths lo hi val v : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val) (vN : M.mem v N) :
    CutLE M (M.app lo v) (M.app hi v) := by
  classical
  by_cases root : v = M.empty
  · subst v
    rw [T.rootLo,T.rootHi]
    exact cut_le_from_not_lt M.laws.infinity.1.1 hn (M.laws.empty_spec _)
  · exact .inr (T.nonempty_nonroot _ vN root)

theorem selected_correction_equal_on_unhit_interval {U : GroupCode M}
    {B n q N space parent depth paths lo hi val v t r A m ranks cur new qo qn pat ps corr : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (vN : M.mem v N)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (unhit : ∀ i, InNode M lo hi v i → ¬M.mem i A) : M.app corr (M.app lo v) = M.app corr (M.app hi v) := by
  have lt := (T.loMap.2 _ vN).1
  have rt := (T.hiMap.2 _ vN).1
  have no := no_selected_in_cut bank.rank.length (eval_interval_ordinals hn T vN).2 bank.rank.map
    (node_cuts_order hn T vN) (P.count _ lt) (P.count _ rt) (fun i h ih => unhit _ ⟨h,ih⟩)
  rw [P.correctionRead _ lt,P.correctionRead _ rt,no]

theorem ancestor_cuts_outside_selected_node {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t v : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (tN : M.mem t N) (vN : M.mem v N)
    (anc : ProperAncestor M depth paths t v) :
    ¬M.mem (M.app lo t) (M.app lo v) ∧ ¬M.mem (M.app hi v) (M.app hi t) := by
  classical
  by_cases root : v = M.empty
  · subst v
    rw [T.rootLo,T.rootHi]
    refine ⟨M.laws.empty_spec _,?_⟩
    rcases (M.mem_succ _ _).mp (T.hiMap.2 _ tN).1 with l|e
    · exact cut_not_reverse hn l
    · exact fun h => not_self M _ (e ▸ h)
  · have s := G.strict t v tN vN root anc
    exact ⟨cut_not_reverse (eval_interval_ordinals hn T tN).1 s.1,
      cut_not_reverse (eval_interval_ordinals hn T vN).2 s.2⟩

/-- Same tree objects and same right values, not merely the same
total. Unhit intervals have equal correction, whereas a hit node
is the selected node itself or an ancestor and has unchanged cuts. -/
theorem ambient_pivot_reconstruct_tree {B U : GroupCode M}
    {f n q N space parent depth paths lo hi val t r A m ranks cur new qo qn pat ps corr : M.obj}
    (IB : LiteralInclusion B U f) (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (tN : M.mem t N)
    (S : WordScan U r n q)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr) :
    InternalEvalTreeCode M U B.carrier n ps N space parent depth paths lo hi val := by
  refine ⟨T.parentCode,T.loMap,T.hiMap,T.valueMap,T.rootLo,T.rootHi,T.nonempty_nonroot,?_⟩
  intro v vN
  have lt := (T.loMap.2 _ vN).1
  have rt := (T.hiMap.2 _ vN).1
  have left := (S.map.2 _ lt).1
  -- At a hit node both old endpoint reads persist.
  classical
  by_cases hit : ∃ i, InNode M lo hi v i ∧ M.mem i A
  · obtain ⟨i,iv,chosen⟩ := hit
    have ends : ¬M.mem (M.app lo t) (M.app lo v) ∧ ¬M.mem (M.app hi v) (M.app hi t) := by
      rcases selected_row_inside_class G bank tN vN chosen iv with eq|anc
      · subst v
        exact ⟨not_self M _,not_self M _⟩
      · exact ancestor_cuts_outside_selected_node hn T G tN vN anc
    rw [P.outside _ lt (.inl ends.1),P.outside _ rt (.inr ends.2)]
    exact T.product _ vN
  · have eq := selected_correction_equal_on_unhit_interval hn T vN bank P
      (fun i iv hi => hit ⟨i,iv,hi⟩)
    have valU := IB.sub _ (T.valueMap.2 _ vN).1
    rw [P.scanRead _ lt,P.scanRead _ rt,← eq]
    exact (U.assoc _ _ _ (P.correctionMap.2 _ lt).1 left valU).trans
      (congrArg (U.prod (M.app corr (M.app lo v))) (T.product _ vN))

end IU16410.DouchaMixed
