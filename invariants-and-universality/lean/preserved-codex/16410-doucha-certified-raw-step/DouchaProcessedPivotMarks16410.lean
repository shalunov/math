import DouchaPivotGoodGraph16410

/-! Internal certificates bounded by the actual node stage and row
ordinal. An exception mark concerns the original nonunit rows only. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 94000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawMarkedPivotNode (M : ZFCModel.{0})
    (seed left right id z N depth paths lo hi v k : M.obj) : Prop :=
  ∀ j a b, RawResidue M z N depth paths lo hi v j →
    M.atPair seed j a → a ≠ id → j ≠ k → M.atPair left j b → M.atPair right j b

theorem dRawMarkedPivotNode (M : ZFCModel.{0})
    (seed left right id z N depth paths lo hi v k : Nat) :
    M.D (fun e => RawMarkedPivotNode M (e seed) (e left) (e right) (e id) (e z)
      (e N) (e depth) (e paths) (e lo) (e hi) (e v) (e k)) := by
  unfold RawMarkedPivotNode
  iterate 3 apply D.every
  exact (dRawResidue M (z+3) (N+3) (depth+3) (paths+3) (lo+3) (hi+3) (v+3) 2).imp
    ((D.atPair M (seed+3) 2 1).imp ((D.equal M 1 (id+3)).neg.imp ((D.equal M 2 (k+3)).neg.imp
      ((D.atPair M (left+3) 2 0).imp (D.atPair M (right+3) 2 0)))))

theorem raw_marked_pivot_node_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val v k seed l r : M.obj}
    (hn : M.mem n M.omega) (vN : M.mem v N)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (S : M.Map seed n U.carrier) (L : M.Map l n U.carrier) (R : M.Map r n U.carrier) :
    RawMarkedPivotNode M seed l r U.id M.empty N depth paths lo hi v k ↔
      ∀ j, NodeResidue M N depth paths lo hi v j → M.app seed j ≠ U.id → j ≠ k → M.app r j = M.app l j := by
  constructor
  · intro h j hj nz ne
    have jn := insertion_residue_row hn T vN hj
    exact map_at R (h j _ _ ((raw_residue_iff U T vN).mpr hj) (S.2 _ jn).2 nz ne (L.2 _ jn).2)
  · intro h j a b raw seedRead anz ne leftRead
    have hj := (raw_residue_iff U T vN).mp raw
    have jn := insertion_residue_row hn T vN hj
    have equal := h j hj (fun eq => anz ((map_at S seedRead).symm.trans eq)) ne
    exact (equal.trans (map_at L leftRead)) ▸ (R.2 _ jn).2

/-- All genuine marks may be retained; no external function selecting
one mark per (possibly nonstandard) node is required. -/
structure ProcessedPivotMarks (M : ZFCModel.{0})
    (seed l r id z n N depth paths lo hi stage marks : M.obj) : Prop where
  relation : M.Rel stage (M.succ n) marks (fun v k => RawMarkedPivotNode M seed l r id z N depth paths lo hi v k)
  covered : ∀ v, M.mem v stage → ∃ k, M.mem k (M.succ n) ∧ M.atPair marks v k

theorem processed_pivot_marks_exists (M : ZFCModel.{0})
    (seed l r id z n N depth paths lo hi stage : M.obj)
    (h : ∀ v, M.mem v stage → ∃ k, M.mem k (M.succ n) ∧ RawMarkedPivotNode M seed l r id z N depth paths lo hi v k) :
    ∃ marks, ProcessedPivotMarks M seed l r id z n N depth paths lo hi stage marks := by
  let env := push seed (push l (push r (push id (push z (push N (push depth (push paths (push lo (M.env hi)))))))))
  obtain ⟨s,H⟩ := M.relate stage (M.succ n) env
    (fun e => RawMarkedPivotNode M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10) (e 11) (e 0) (e 1))
    (dRawMarkedPivotNode M 5 6 7 8 9 10 11 12 13 14 0 1)
  change M.Rel stage (M.succ n) s (fun v k => RawMarkedPivotNode M seed l r id z N depth paths lo hi v k) at H
  refine ⟨s,H,?_⟩
  intro v hv
  obtain ⟨k,kt,hk⟩ := h v hv
  exact ⟨k,kt,(H.2 _ _ hv kt).mpr hk⟩

/-- The old verified marks survive exactly when their residue reads do;
the new mark is checked separately on the actual output tape. -/
theorem processed_pivot_marks_succ {U : GroupCode M}
    {B n q N space parent depth paths lo hi val stage marks seed l r r' chosen : M.obj}
    (hn : M.mem n M.omega) (sN : M.mem stage N)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (S : M.Map seed n U.carrier) (L : M.Map l n U.carrier)
    (R : M.Map r n U.carrier) (R' : M.Map r' n U.carrier)
    (old : ProcessedPivotMarks M seed l r U.id M.empty n N depth paths lo hi stage marks)
    (unchanged : ∀ v, M.mem v stage → ∀ j, NodeResidue M N depth paths lo hi v j → M.app r' j = M.app r j)
    (chosenTop : M.mem chosen (M.succ n))
    (new : RawMarkedPivotNode M seed l r' U.id M.empty N depth paths lo hi stage chosen) :
    ∃ marks', ProcessedPivotMarks M seed l r' U.id M.empty n N depth paths lo hi (M.succ stage) marks' ∧
      M.atPair marks' stage chosen := by
  obtain ⟨out,C⟩ := processed_pivot_marks_exists M seed l r' U.id M.empty n N depth paths lo hi (M.succ stage)
    (fun v vnext => by
      rcases (M.mem_succ _ _).mp vnext with earlier|rfl
      · have vN := M.omega_ord.2.1 _ T.parentCode.nodeCount _ sN _ earlier
        obtain ⟨k,kt,read⟩ := old.covered v earlier
        have mark := (old.relation.2 v k earlier kt).mp read
        refine ⟨k,kt,(raw_marked_pivot_node_iff hn vN T S L R').mpr ?_⟩
        intro j hj nz ne
        exact (unchanged v earlier j hj).trans ((raw_marked_pivot_node_iff hn vN T S L R).mp mark j hj nz ne)
      · exact ⟨chosen,chosenTop,new⟩)
  exact ⟨out,C,(C.relation.2 _ _ ((M.mem_succ _ _).mpr (.inr rfl)) chosenTop).mpr new⟩

end IU16410.DouchaMixed
