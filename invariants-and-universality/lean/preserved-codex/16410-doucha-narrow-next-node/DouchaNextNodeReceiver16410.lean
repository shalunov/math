import DouchaNarrowNextNode16410

/-! Bind the literal previous splice outputs and execute a distinct
node from their surviving core. No previous endpoint law is read. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 93000000
set_option maxRecDepth 23000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem pivot_core_from_checked_splice {B L R F U : GroupCode M}
    {d e df n Q N space parent depth paths lo hi val x y l r p q costs old t A flags m ranks
      cur new qs ns pat ps corr charge act oldS newS totals : M.obj}
    {selBound bound : Radius M}
    (S : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qs ns pat ps corr)
    (C : AmbientSelectedCharges M F df n m A ranks cur Q l costs pat charge act newS selBound)
    (A0 : AmbientSpliceBudget M Q n m cur costs charge old totals oldS newS bound)
    (T : ReconstructedPivotTree M B L R U d e n r pat ps N space parent depth paths lo hi val t A flags l charge) :
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l pat p ps charge totals :=
  ⟨S.leftWord,P.word,S.leftScan,P.scan,T.tree,T.geometry,T.factors,S.slim,T.paired,S.leftValue,
    P.endRead.trans S.rightValue,C.costMap,A0.ambient⟩

/-- Exact next-node compatibility of consecutive narrow states. The
second node was not modified by the first, including its old costs. -/
theorem narrow_symmetrization_after_previous {B L R U : GroupCode M}
    {f g h d e n Q N space parent depth paths lo hi val x y l r p costs old t pat ps charge totals : M.obj}
    {previous : Radius M}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega)
    (V : NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
      x y l r p costs old t pat ps charge totals previous)
    {v : M.obj} (vN : M.mem v N) (different : v ≠ t)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi v)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (active : ∃ j, NodeResidue M N depth paths lo hi v j ∧ M.app r j ≠ U.id) :
    ∃ r0 : Radius M, M.app totals n = M.ordered r0.num r0.den ∧
      ∀ bound : Radius M, r0.le bound → ¬bound.le r0 →
        ∃ pat' ps' charge' totals', NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
          x y l pat p charge totals v pat' ps' charge' totals' bound := by
  apply narrow_next_node_symmetrization IB IL IR DL DR Qprod hn vN V.state
    (V.futureSimple v vN different simple) overlap
  obtain ⟨j,rv,nz⟩ := active
  exact ⟨j,rv,fun e => nz ((V.unaffected v vN different j rv).1.symm.trans e)⟩

end IU16410.DouchaMixed
