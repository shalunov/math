import DouchaSymRowRoster16410

/-! The actual children of a node are recovered from the existing
depth/path graphs. Interior rows not in the residue belong to one
immediate child; same-depth child intervals do not share a row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def ImmediateEvalChild (M : ZFCModel.{0}) (depth paths t c : M.obj) : Prop :=
  ProperAncestor M depth paths c t ∧ M.app depth c = M.succ (M.app depth t)

theorem eval_interval_ordinals {U : GroupCode M} {B n q N space parent depth paths lo hi val t : M.obj}
    (hn : M.mem n M.omega) (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (tN : M.mem t N) :
    M.mem (M.app lo t) M.omega ∧ M.mem (M.app hi t) M.omega :=
  ⟨M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ (T.loMap.2 _ tN).1,
    M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ (T.hiMap.2 _ tN).1⟩

theorem row_inside_ancestor {U : GroupCode M} {B n q N space parent depth paths lo hi val s t i : M.obj}
    (hn : M.mem n M.omega) (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (sN : M.mem s N) (tN : M.mem t N)
    (anc : ProperAncestor M depth paths s t) (si : InNode M lo hi s i) : InNode M lo hi t i := by
  classical
  by_cases root : t = M.empty
  · subst t
    unfold InNode
    rw [T.rootLo,T.rootHi]
    exact ⟨collapse_cut_below hn (T.hiMap.2 _ sN).1 si.1, M.laws.empty_spec _⟩
  · obtain ⟨strictL,strictR⟩ := G.strict s t sN tN root anc
    have loS := (eval_interval_ordinals hn T sN).1
    have hiT := (eval_interval_ordinals hn T tN).2
    exact ⟨M.omega_ord.2.1 _ hiT _ strictR _ si.1,fun bad => si.2 (M.omega_ord.2.1 _ loS _ strictL _ bad)⟩

theorem two_immediate_children_separate {N space parent depth paths lo hi t c d i : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (cN : M.mem c N) (dN : M.mem d N)
    (hc : ImmediateEvalChild M depth paths t c) (hd : ImmediateEvalChild M depth paths t d)
    (ic : InNode M lo hi c i) (id : InNode M lo hi d i) : c = d := by
  rcases G.laminar c d i cN dN ic id with eq|left|right
  · exact eq
  · exact (not_self M _ ((hd.2.trans hc.2.symm) ▸ ancestor_depth_lt T cN left)).elim
  · exact (not_self M _ ((hc.2.trans hd.2.symm) ▸ ancestor_depth_lt T dN right)).elim

theorem residue_or_immediate_child {U : GroupCode M} {B n q N space parent depth paths lo hi val t i : M.obj}
    (hn : M.mem n M.omega) (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (tN : M.mem t N) (ti : InNode M lo hi t i) :
    NodeResidue M N depth paths lo hi t i ∨
       ∃ c, M.mem c N ∧ ImmediateEvalChild M depth paths t c ∧ InNode M lo hi c i := by
  classical
  by_cases h : ∃ s, M.mem s N ∧ ProperAncestor M depth paths s t ∧ InNode M lo hi s i
  · obtain ⟨s,sN,anc,si⟩ := h
    have td := ancestor_depth_lt T.parentCode sN anc
    have sw := (T.parentCode.depthMap.2 _ sN).1
    rcases collapse_succ_le sw td with eq|lt
    · exact .inr ⟨s,sN,⟨anc,eq.symm⟩,si⟩
    · obtain ⟨c,cN,sc,dep⟩ := ancestor_at_depth T.parentCode sN lt
      have ci := row_inside_ancestor hn T G sN cN sc si
      have tc : M.mem (M.app depth t) (M.app depth c) :=
        dep.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
      have ca : ProperAncestor M depth paths c t := by
        rcases G.laminar c t i cN tN ci ti with eq|yes|bad
        · exact (not_self M _ ((congrArg (M.app depth) eq) ▸ tc)).elim
        · exact yes
        · exact (not_self M _ (M.omega_ord.2.1 _ (T.parentCode.depthMap.2 _ cN).1 _
            tc _ (ancestor_depth_lt T.parentCode tN bad))).elim
      exact .inr ⟨c,cN,⟨ca,dep⟩,ci⟩
  · exact .inl ⟨ti,fun s sn anc si => h ⟨s,sn,anc,si⟩⟩

def RawImmediateEvalChild (M : ZFCModel.{0}) (z depth paths t c : M.obj) : Prop :=
  RawAncestor M z depth paths c t ∧
  ∃ a b, M.atPair depth t a ∧ M.atPair depth c b ∧ b = M.succ a

theorem dRawImmediateEvalChild (M : ZFCModel.{0}) (z depth paths t c : Nat) :
    M.D (fun e => RawImmediateEvalChild M (e z) (e depth) (e paths) (e t) (e c)) := by
  unfold RawImmediateEvalChild
  exact (dRawAncestor M z depth paths c t).both (D.some (D.some
    ((D.atPair M (depth+2) (t+2) 1).both ((D.atPair M (depth+2) (c+2) 0).both (D.succEq M 0 1)))))

theorem raw_immediate_eval_child_iff {N space parent depth paths t c : M.obj}
    (T : InternalParentCode M N space parent depth paths) (tN : M.mem t N) (cN : M.mem c N) :
    RawImmediateEvalChild M M.empty depth paths t c ↔ ImmediateEvalChild M depth paths t c := by
  constructor
  · rintro ⟨anc,a,b,hr,cr,eq⟩
    exact ⟨(raw_ancestor_iff T cN).mp anc,
      ((map_at T.depthMap cr).trans eq).trans (congrArg M.succ (map_at T.depthMap hr).symm)⟩
  · intro h
    exact ⟨(raw_ancestor_iff T cN).mpr h.1,_,_,(T.depthMap.2 _ tN).2,(T.depthMap.2 _ cN).2,h.2⟩

end IU16410.DouchaMixed
