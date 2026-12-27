import DouchaLocalPivotTotal16410

/-! Raw augmented states retain the actual processed relation along
with the old four mutable maps. Its mark graph lies in the power set
of one bounded model Cartesian product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 106000000
set_option maxRecDepth 24500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawProcessedPivotMarks (M : ZFCModel.{0})
    (seed l r id z top N depth paths lo hi stage marks : M.obj) : Prop :=
  M.Rel stage top marks (fun v k => RawMarkedPivotNode M seed l r id z N depth paths lo hi v k) ∧
  ∀ v, M.mem v stage → ∃ k, M.mem k top ∧ M.atPair marks v k

theorem dRawProcessedPivotMarks (M : ZFCModel.{0})
    (seed l r id z top N depth paths lo hi stage marks : Nat) :
    M.D (fun s => RawProcessedPivotMarks M (s seed) (s l) (s r) (s id) (s z) (s top)
      (s N) (s depth) (s paths) (s lo) (s hi) (s stage) (s marks)) := by
  unfold RawProcessedPivotMarks Rel
  apply D.both
  · apply D.both
    · apply D.every
      apply D.imp (D.atom M 0 (marks+1))
      iterate 2 apply D.some
      exact (D.atom M 1 (stage+3)).both ((D.atom M 0 (top+3)).both (D.orderedEq M 2 1 0))
    · iterate 2 apply D.every
      exact (D.atom M 1 (stage+2)).imp ((D.atom M 0 (top+2)).imp
        ((D.atPair M (marks+2) 1 0).iff
          (dRawMarkedPivotNode M (seed+2) (l+2) (r+2) (id+2) (z+2) (N+2)
            (depth+2) (paths+2) (lo+2) (hi+2) 1 0)))
  · exact D.every ((D.atom M 0 (stage+1)).imp (D.some ((D.atom M 0 (top+2)).both (D.atPair M (marks+2) 1 0))))

theorem raw_processed_pivot_marks_iff {seed l r id z n N depth paths lo hi stage marks : M.obj} :
    RawProcessedPivotMarks M seed l r id z (M.succ n) N depth paths lo hi stage marks ↔
      ProcessedPivotMarks M seed l r id z n N depth paths lo hi stage marks :=
  ⟨fun ⟨h,c⟩ => ⟨h,c⟩,fun h => ⟨h.relation,h.covered⟩⟩

def RawFuturePivotSeed (M : ZFCModel.{0})
    (seed r z N depth paths lo hi stage : M.obj) : Prop :=
  ∀ v j a, M.mem v N → ¬M.mem v stage → RawResidue M z N depth paths lo hi v j →
    M.atPair seed j a → M.atPair r j a

theorem dRawFuturePivotSeed (M : ZFCModel.{0}) (seed r z N depth paths lo hi stage : Nat) :
    M.D (fun e => RawFuturePivotSeed M (e seed) (e r) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e stage)) := by
  unfold RawFuturePivotSeed
  iterate 3 apply D.every
  exact (D.atom M 2 (N+3)).imp ((D.atom M 2 (stage+3)).neg.imp
    ((dRawResidue M (z+3) (N+3) (depth+3) (paths+3) (lo+3) (hi+3) 2 1).imp
    ((D.atPair M (seed+3) 1 0).imp (D.atPair M (r+3) 1 0))))

theorem raw_future_pivot_seed_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val stage seed r : M.obj}
    (hn : M.mem n M.omega) (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (S : M.Map seed n U.carrier) (R : M.Map r n U.carrier) :
    RawFuturePivotSeed M seed r M.empty N depth paths lo hi stage ↔
      ∀ v, M.mem v N → ¬M.mem v stage → ∀ j, NodeResidue M N depth paths lo hi v j →
        M.app r j = M.app seed j := by
  constructor
  · intro h v vN vf j rs
    have jn := insertion_residue_row hn T vN rs
    exact map_at R (h v j _ vN vf ((raw_residue_iff U T vN).mpr rs) (S.2 _ jn).2)
  · intro h v j a vN vf rs edge
    have hj := (raw_residue_iff U T vN).mp rs
    exact ((h v vN vf j hj).trans (map_at S edge)) ▸ (R.2 _ (insertion_residue_row hn T vN hj)).2

def PackAugmentedPivot (M : ZFCModel.{0}) (r q costs totals marks : M.obj) : M.obj :=
  M.ordered (PackPivot M r q costs totals) marks

structure AugmentedPivotBox (M : ZFCModel.{0}) (N n CoreBox Box : M.obj) : Prop where
  bounded : ∃ P, M.Product N (M.succ n) P ∧ M.Product CoreBox (M.power P) Box

theorem augmented_pivot_box_exists (M : ZFCModel.{0}) (N n CoreBox : M.obj) :
    ∃ Box, AugmentedPivotBox M N n CoreBox Box := by
  obtain ⟨P,h⟩ := M.cartesian N (M.succ n)
  obtain ⟨Box,HB⟩ := M.cartesian CoreBox (M.power P)
  exact ⟨Box,P,h,HB⟩

theorem AugmentedPivotBox.cover {N n CoreBox Box stage r q c t marks seed l id z depth paths lo hi : M.obj}
    (H : AugmentedPivotBox M N n CoreBox Box)
    (stageSub : M.sub stage N) (core : M.mem (PackPivot M r q c t) CoreBox)
    (R : ProcessedPivotMarks M seed l r id z n N depth paths lo hi stage marks) :
    M.mem (PackAugmentedPivot M r q c t marks) Box := by
  obtain ⟨P,HP,HBox⟩ := H.bounded
  refine (HBox _).mpr ⟨_,marks,core,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro x hx
  obtain ⟨v,k,hv,hk,eq⟩ := R.relation.1 x hx
  exact (HP x).mpr ⟨v,k,stageSub v hv,hk,eq⟩

end IU16410.DouchaMixed
