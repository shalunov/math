import DouchaAncestorDepth16410

/-! Neither transfer seam of one nonroot node is an endpoint of any
strictly deeper node. The proof keeps the actual half-open intervals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem same_depth_at {N space parent depth paths lo hi s t i : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (tn : M.mem t N) (dep : M.app depth s = M.app depth t)
    (S : InNode M lo hi s i) (I : InNode M lo hi t i) : s = t := by
  rcases G.laminar s t i sn tn S I with e|left|right
  · exact e
  · exact (not_self M _ (dep.symm ▸ ancestor_depth_lt T sn left)).elim
  · exact (not_self M _ (dep ▸ ancestor_depth_lt T tn right)).elim

private theorem predecessor_not_below {p a : M.obj}
    (pω : M.mem p M.omega) (aP : M.mem a (M.succ p)) : ¬M.mem p a := by
  intro bad
  rcases (M.mem_succ _ _).mp aP with ap|rfl
  · exact not_self M _ (M.omega_ord.2.1 _ pω _ ap _ bad)
  · exact not_self M _ bad

/-- The earlier identity of a deeper node cannot be changed by either
an entry- or exit-side transfer for this shallower nonroot. -/
theorem deeper_node_misses_both_seams {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val s t : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (nonroot : s ≠ M.empty) (tn : M.mem t N)
    (strict : M.mem (M.app depth s) (M.app depth t)) :
    (M.app lo t ≠ M.app lo s ∧ M.app hi t ≠ M.app lo s) ∧
    (M.app lo t ≠ M.app hi s ∧ M.app hi t ≠ M.app hi s) := by
  obtain ⟨u,un,anc,dep⟩ := ancestor_at_depth T.parentCode tn strict
  have noU : u ≠ M.empty := by
    intro eq
    have sz : M.app depth s = M.empty := dep.symm.trans ((congrArg (M.app depth) eq).trans T.parentCode.depthRoot)
    exact M.succ_ne _ ((T.parentCode.depthStep s sn nonroot).symm.trans sz)
  have nt : t ≠ M.empty := by
    intro e
    exact M.laws.empty_spec _ (((congrArg (M.app depth) e).trans T.parentCode.depthRoot) ▸ strict)
  have g := G.strict t u tn un noU anc
  have nth := T.nonempty_nonroot t tn nt
  have nsh := T.nonempty_nonroot s sn nonroot
  have nωtop := M.laws.infinity.1.2 _ hn
  have hiTω := M.omega_ord.1 _ nωtop _ (T.hiMap.2 _ tn).1
  have hiUω := M.omega_ord.1 _ nωtop _ (T.hiMap.2 _ un).1
  have loT : M.mem (M.app lo u) (M.app lo t) ∧ M.mem (M.app lo t) (M.app hi u) :=
    ⟨g.1,M.omega_ord.2.1 _ hiUω _ g.2 _ nth⟩
  have hiT : M.mem (M.app lo u) (M.app hi t) ∧ M.mem (M.app hi t) (M.app hi u) :=
    ⟨M.omega_ord.2.1 _ hiTω _ nth _ g.1,g.2⟩
  have read {x : M.obj} (inside : M.mem (M.app lo u) x ∧ M.mem x (M.app hi u)) :
      x ≠ M.app lo s ∧ x ≠ M.app hi s := by
    have xω := M.omega_ord.1 _ hiUω _ inside.2
    constructor
    · intro eq
      have InS : InNode M lo hi s x := ⟨eq.symm ▸ nsh,fun h => not_self M _ (eq ▸ h)⟩
      have InU : InNode M lo hi u x :=
        ⟨inside.2,fun h => not_self M _ (M.omega_ord.2.1 _ xω _ inside.1 _ h)⟩
      have se := same_depth_at T.parentCode G sn un dep.symm InS InU
      exact not_self M _ (eq ▸ (se.symm ▸ inside.1))
    · intro eq
      have nonZero : x ≠ M.empty := nonempty_set (eq.symm ▸ nsh)
      obtain ⟨p,pω,px⟩ := (M.pred x xω).resolve_left nonZero
      have piX : M.mem p x := px.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
      have xs : M.mem (M.app lo s) (M.succ p) := px ▸ (eq.symm ▸ nsh)
      have xu : M.mem (M.app lo u) (M.succ p) := px ▸ inside.1
      have InS : InNode M lo hi s p := ⟨eq ▸ piX,predecessor_not_below pω xs⟩
      have InU : InNode M lo hi u p :=
        ⟨M.omega_ord.2.1 _ hiUω _ inside.2 _ piX,predecessor_not_below pω xu⟩
      have se := same_depth_at T.parentCode G sn un dep.symm InS InU
      exact not_self M _ (eq ▸ (se.symm ▸ inside.2))
  exact ⟨⟨(read loT).1,(read hiT).1⟩,⟨(read loT).2,(read hiT).2⟩⟩

/-- Exact native preservation clauses needed by a later depthwise
sequence. The same structure covers values already equal to identity. -/
theorem deep_values_survive_transfer {U : GroupCode M} {F : GroupCode M}
    {n scan N space parent depth paths lo hi val s t cut a new : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U F.carrier n scan N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (nonroot : s ≠ M.empty) (tn : M.mem t N)
    (strict : M.mem (M.app depth s) (M.app depth t))
    (side : cut = M.app lo s ∨ cut = M.app hi s)
    (read : NodeValueReadback M F N lo hi val cut a new) :
    M.app new t = M.app val t := by
  obtain ⟨L,R⟩ := deeper_node_misses_both_seams hn T G sn nonroot tn strict
  exact side.elim (fun eq => read.unchanged t tn (eq.symm ▸ L.1) (eq.symm ▸ L.2))
    (fun eq => read.unchanged t tn (eq.symm ▸ R.1) (eq.symm ▸ R.2))

end IU16410.DouchaMixed

