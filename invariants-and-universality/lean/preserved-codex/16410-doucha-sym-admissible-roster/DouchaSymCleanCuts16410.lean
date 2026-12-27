import DouchaSymChildGeometry16410

/-! Boundary facts for the skip proof: both outer cuts are clean,
the lower cut of each child is clean, and a child-end skip never
reaches outside the actual interval of the parent. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 46000000
set_option maxRecDepth 15000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem cut_not_reverse {a b : M.obj} (bw : M.mem b M.omega) (lt : M.mem a b) : ¬M.mem b a :=
  fun h => not_self M _ (M.omega_ord.2.1 _ bw _ lt _ h)

theorem cut_le_from_not_lt {a b : M.obj} (aw : M.mem a M.omega) (bw : M.mem b M.omega)
    (h : ¬M.mem b a) : CutLE M a b := by
  rcases M.omega_ord.2.2 _ _ aw bw with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exact (h gt).elim

theorem cut_le_le {a b c : M.obj} (cw : M.mem c M.omega)
    (x : CutLE M a b) (y : CutLE M b c) : CutLE M a c :=
  x.elim (fun e => e.symm ▸ y) (fun h => .inr (y.elim (fun e => e ▸ h) (fun l => M.omega_ord.2.1 _ cw _ l _ h)))

theorem cut_le_lt {a b c : M.obj} (cw : M.mem c M.omega)
    (x : CutLE M a b) (y : M.mem b c) : M.mem a c :=
  x.elim (fun e => e.symm ▸ y) (fun h => M.omega_ord.2.1 _ cw _ y _ h)

theorem cut_lt_le {a b c : M.obj} (cw : M.mem c M.omega)
    (x : M.mem a b) (y : CutLE M b c) : M.mem a c :=
  y.elim (fun e => e ▸ x) (fun h => M.omega_ord.2.1 _ cw _ h _ x)

theorem cut_le_no_reverse {a b : M.obj} (bw : M.mem b M.omega)
    (le : CutLE M a b) : ¬M.mem b a :=
  le.elim (fun e h => not_self M _ (e ▸ h)) (cut_not_reverse bw)

def CleanEvalCut (M : ZFCModel.{0}) (N depth paths lo hi t k : M.obj) : Prop :=
  ∀ c, M.mem c N → ImmediateEvalChild M depth paths t c →
    ¬(M.mem (M.app lo c) k ∧ M.mem k (M.app hi c))

def RawCleanEvalCut (M : ZFCModel.{0}) (z N depth paths lo hi t k : M.obj) : Prop :=
  ∀ c a b, M.mem c N → RawImmediateEvalChild M z depth paths t c →
    M.atPair lo c a → M.atPair hi c b → ¬(M.mem a k ∧ M.mem k b)

theorem dRawCleanEvalCut (M : ZFCModel.{0}) (z N depth paths lo hi t k : Nat) :
    M.D (fun e => RawCleanEvalCut M (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e t) (e k)) := by
  unfold RawCleanEvalCut
  iterate 3 apply D.every
  exact (D.atom M 2 (N+3)).imp ((dRawImmediateEvalChild M (z+3) (depth+3) (paths+3) (t+3) 2).imp
    ((D.atPair M (lo+3) 2 1).imp ((D.atPair M (hi+3) 2 0).imp
      ((D.atom M 1 (k+3)).both (D.atom M (k+3) 0)).neg)))

theorem raw_clean_eval_cut_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t k : M.obj}
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val) (tN : M.mem t N) :
    RawCleanEvalCut M M.empty N depth paths lo hi t k ↔ CleanEvalCut M N depth paths lo hi t k := by
  constructor
  · intro h c cN hc
    exact h _ _ _ cN ((raw_immediate_eval_child_iff T.parentCode tN cN).mpr hc)
      (T.loMap.2 _ cN).2 (T.hiMap.2 _ cN).2
  · intro h c a b cN hc ca cb
    rw [← map_at T.loMap ca,← map_at T.hiMap cb]
    exact h _ cN ((raw_immediate_eval_child_iff T.parentCode tN cN).mp hc)

theorem immediate_child_cuts {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t c : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (tN : M.mem t N) (cN : M.mem c N)
    (hc : ImmediateEvalChild M depth paths t c) :
    CutLE M (M.app lo t) (M.app lo c) ∧ CutLE M (M.app hi c) (M.app hi t) := by
  classical
  by_cases te : t = M.empty
  · subst t
    rw [T.rootLo,T.rootHi]
    exact ⟨cut_le_from_not_lt M.laws.infinity.1.1 (eval_interval_ordinals hn T cN).1 (M.laws.empty_spec _),
      ((M.mem_succ _ _).mp (T.hiMap.2 _ cN).1).elim Or.inr Or.inl⟩
  · have s := G.strict c t cN tN te hc.1
    exact ⟨.inr s.1,.inr s.2⟩

theorem immediate_child_nonempty {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t c : M.obj}
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (cN : M.mem c N) (hc : ImmediateEvalChild M depth paths t c) :
    M.mem (M.app lo c) (M.app hi c) := by
  apply T.nonempty_nonroot _ cN
  intro eq
  exact M.succ_ne _ (hc.2.symm.trans ((congrArg (M.app depth) eq).trans T.parentCode.depthRoot))

theorem clean_node_endpoints {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (tN : M.mem t N) :
    CleanEvalCut M N depth paths lo hi t (M.app lo t) ∧
    CleanEvalCut M N depth paths lo hi t (M.app hi t) := by
  refine ⟨fun c cN hc bad => ?_,fun c cN hc bad => ?_⟩
  · exact cut_le_no_reverse (eval_interval_ordinals hn T cN).1
      (immediate_child_cuts hn T G tN cN hc).1 bad.1
  · exact cut_le_no_reverse (eval_interval_ordinals hn T tN).2
      (immediate_child_cuts hn T G tN cN hc).2 bad.2

theorem child_start_is_clean {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t c : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (cN : M.mem c N)
    (hc : ImmediateEvalChild M depth paths t c) :
    CleanEvalCut M N depth paths lo hi t (M.app lo c) := by
  intro d dN hd bad
  have insideC : InNode M lo hi c (M.app lo c) :=
    ⟨immediate_child_nonempty T cN hc,not_self M _⟩
  have insideD : InNode M lo hi d (M.app lo c) :=
    ⟨bad.2,cut_not_reverse (eval_interval_ordinals hn T cN).1 bad.1⟩
  have eq := two_immediate_children_separate T.parentCode G cN dN hc hd insideC insideD
  exact not_self M _ (eq.symm ▸ bad.1)

theorem residue_row_is_clean {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t i : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val) (tN : M.mem t N)
    (r : NodeResidue M N depth paths lo hi t i) :
    CleanEvalCut M N depth paths lo hi t i := by
  intro c cN hc bad
  have iN := insertion_residue_row hn T tN r
  exact r.2 c cN hc.1 ⟨bad.2,cut_not_reverse (M.omega_ord.1 _ hn _ iN) bad.1⟩

end IU16410.DouchaMixed
