import DouchaProcessedPivotMarks16410

/-! First-order local transition on two values of the existing pivot
box. This is the active selected-node case, not a seriality claim. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 95000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawOtherPivotReads (M : ZFCModel.{0})
    (before after oldCosts costs z N depth paths lo hi t : M.obj) : Prop :=
  ∀ v j a b, M.mem v N → v ≠ t → RawResidue M z N depth paths lo hi v j →
    M.atPair before j a → M.atPair oldCosts j b → M.atPair after j a ∧ M.atPair costs j b

theorem dRawOtherPivotReads (M : ZFCModel.{0})
    (before after oldCosts costs z N depth paths lo hi t : Nat) :
    M.D (fun e => RawOtherPivotReads M (e before) (e after) (e oldCosts) (e costs) (e z) (e N)
      (e depth) (e paths) (e lo) (e hi) (e t)) := by
  unfold RawOtherPivotReads
  iterate 4 apply D.every
  exact (D.atom M 3 (N+4)).imp ((D.equal M 3 (t+4)).neg.imp
    ((dRawResidue M (z+4) (N+4) (depth+4) (paths+4) (lo+4) (hi+4) 3 2).imp
    ((D.atPair M (before+4) 2 1).imp ((D.atPair M (oldCosts+4) 2 0).imp
      ((D.atPair M (after+4) 2 1).both (D.atPair M (costs+4) 2 0))))))

theorem raw_other_pivot_reads_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t r r' Q costs costs' : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (R : M.Map r n U.carrier) (R' : M.Map r' n U.carrier)
    (C : M.Map costs n Q) (C' : M.Map costs' n Q) :
    RawOtherPivotReads M r r' costs costs' M.empty N depth paths lo hi t ↔
      ∀ v, M.mem v N → v ≠ t → ∀ j, NodeResidue M N depth paths lo hi v j →
        M.app r' j = M.app r j ∧ M.app costs' j = M.app costs j := by
  constructor
  · intro h v vN ne j rs
    have jn := insertion_residue_row hn T vN rs
    obtain ⟨a,b⟩ := h v j _ _ vN ne ((raw_residue_iff U T vN).mpr rs) (R.2 _ jn).2 (C.2 _ jn).2
    exact ⟨map_at R' a,map_at C' b⟩
  · intro h v j a b hN ne rs ra cb
    have hv := (raw_residue_iff U T hN).mp rs
    have jn := insertion_residue_row hn T hN hv
    obtain ⟨ar,bc⟩ := h v hN ne j hv
    exact ⟨(ar.trans (map_at R ra)) ▸ (R'.2 _ jn).2,(bc.trans (map_at C cb)) ▸ (C'.2 _ jn).2⟩

def RawAtPivotCap (M : ZFCModel.{0}) (caps t omega z one n totals : M.obj) : Prop :=
  ∃ a b code, code = M.ordered a b ∧ M.atPair caps t code ∧
    IsRadius M omega z a b ∧ Terminal M omega z one n totals a b

theorem dRawAtPivotCap (M : ZFCModel.{0}) (caps t omega z one n totals : Nat) :
    M.D (fun e => RawAtPivotCap M (e caps) (e t) (e omega) (e z) (e one) (e n) (e totals)) := by
  unfold RawAtPivotCap
  iterate 3 apply D.some
  exact (D.orderedEq M 0 2 1).both ((D.atPair M (caps+3) (t+3) 0).both
    ((dIsRadius M (omega+3) (z+3) 2 1).both (dTerminal M (omega+3) (z+3) (one+3) (n+3) (totals+3) 2 1)))

theorem raw_at_pivot_cap_of_terminal {caps stage dom Q n totals : M.obj} {r : Radius M}
    (C : M.Map caps dom Q) (sdom : M.mem stage dom)
    (cap : M.app caps stage = M.ordered r.num r.den)
    (bound : Terminal M M.omega M.empty M.one n totals r.num r.den) :
    RawAtPivotCap M caps stage M.omega M.empty M.one n totals :=
  ⟨r.num,r.den,_,rfl,cap ▸ (C.2 _ sdom).2,radius_valid r,bound⟩

def RawSelectedPivotStep (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps t k pivot before after : M.obj) : Prop :=
  ∃ r q costs totals r' q' costs' totals' next,
    RawPackPivot M before r q costs totals ∧ RawPackPivot M after r' q' costs' totals' ∧
    next = M.succ t ∧ M.mem t N ∧ M.mem k n ∧ RawResidue M z N depth paths lo hi t k ∧
    ¬M.atPair seed k id ∧ M.atPair r' k pivot ∧
    RawMarkedPivotNode M seed l r' id z N depth paths lo hi t k ∧
    RawOtherPivotReads M r r' costs costs' z N depth paths lo hi t ∧
    RawAtPivotCap M caps t omega z one n totals ∧ RawAtPivotCap M caps next omega z one n totals'

theorem dRawSelectedPivotStep (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps t k pivot before after : Nat) :
    M.D (fun e => RawSelectedPivotStep M (e seed) (e l) (e id) (e omega) (e z) (e one)
      (e N) (e depth) (e paths) (e lo) (e hi) (e n) (e caps) (e t) (e k) (e pivot) (e before) (e after)) := by
  unfold RawSelectedPivotStep
  iterate 9 apply D.some
  apply D.both (dRawPackPivot M (before+9) 8 7 6 5)
  apply D.both (dRawPackPivot M (after+9) 4 3 2 1)
  apply D.both (D.succEq M 0 (t+9))
  apply D.both (D.atom M (t+9) (N+9))
  apply D.both (D.atom M (k+9) (n+9))
  apply D.both (dRawResidue M (z+9) (N+9) (depth+9) (paths+9) (lo+9) (hi+9) (t+9) (k+9))
  apply D.both (D.atPair M (seed+9) (k+9) (id+9)).neg
  apply D.both (D.atPair M 4 (k+9) (pivot+9))
  apply D.both (dRawMarkedPivotNode M (seed+9) (l+9) 4 (id+9) (z+9)
    (N+9) (depth+9) (paths+9) (lo+9) (hi+9) (t+9) (k+9))
  apply D.both (dRawOtherPivotReads M 8 4 6 2 (z+9) (N+9) (depth+9) (paths+9) (lo+9) (hi+9) (t+9))
  exact (dRawAtPivotCap M (caps+9) (t+9) (omega+9) (z+9) (one+9) (n+9) 5).both
    (dRawAtPivotCap M (caps+9) 0 (omega+9) (z+9) (one+9) (n+9) 1)

end IU16410.DouchaMixed
