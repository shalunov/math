import DouchaAmbientTreeRoles16410

/-! Combine the exact ambient budget, local residue roles, all old node
values and the real unchanged-flag boundary. This is one signed node. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 97000000
set_option maxRecDepth 23000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure ReconstructedPivotTree (M : ZFCModel.{0}) (B L R U : GroupCode M)
    (d e n old pat ps N space parent depth paths lo hi val t A flags l charge : M.obj) : Prop where
  tree : InternalEvalTreeCode M U B.carrier n ps N space parent depth paths lo hi val
  geometry : TreeIntervalGeometry M N depth paths lo hi
  roles : OriginalResidueRoles M L.carrier R.carrier old pat N depth paths lo hi
  factors : ResidueInFactor M L.carrier R.carrier pat N depth paths lo hi
  paired : MultipliableTape M L R d e n l pat charge
  unaffected : ∀ v, M.mem v N → v ≠ t → ∀ j, NodeResidue M N depth paths lo hi v j →
    M.app pat j = M.app old j
  endpoints : ∀ v, M.mem v N → v ≠ M.empty → v ≠ t → EndsZero M B.carrier pat flags lo hi v
  components : ResidueComponentLaw M n flags N depth paths lo hi
  neighbors : ResidueNeighborLaw M flags N depth paths lo hi
  allLocal : EvalLocalLaw M B.carrier L.carrier R.carrier n pat flags N depth paths lo hi ↔
    (t ≠ M.empty → SelectedEndpointTests M B.carrier pat flags lo hi t A)

theorem ambient_pivot_pair_roles {F L R U : GroupCode M}
    {df d e n m A ranks cur a b r q new qo qn pat ps corr Q l costs charge active totals : M.obj}
    {bound : Radius M}
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (P : AmbientSelectedPivot M U n m A ranks cur a b r q new qo qn pat ps corr)
    (C : AmbientSelectedCharges M F df n m A ranks cur Q l costs pat charge active totals bound)
    (old : MultipliableTape M L R d e n l r costs) :
    MultipliableTape M L R d e n l pat charge := by
  intro j jn
  classical
  by_cases hit : M.mem j A
  · have cut := (C.selected j jn hit).2
    rcases side with ⟨f,g⟩|⟨f,g⟩
    · exact .inl (f ▸ g ▸ cut)
    · exact .inr (f ▸ g ▸ cut)
  · rw [P.unchosen _ jn hit,C.untouched _ jn hit]
    exact old j jn

theorem ambient_pivot_tree_from_exact_arms {B L R F U : GroupCode M}
    {f n m q N space parent depth paths lo hi val t r A ranks cur new qo qn pat ps corr
      df d e Q x y l p costs l' r' c p' totals flags charge active newTotals : M.obj}
    {bound : Radius M}
    (IB : LiteralInclusion B U f) (hn : M.mem n M.omega) (tN : M.mem t N)
    (state : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (simple : ∀ j, M.mem j n → M.mem (M.app r j) B.carrier → M.app r j = U.id)
    (overlap : ∀ w, M.mem w L.carrier → M.mem w R.carrier → M.mem w B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' qo totals)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (C : AmbientSelectedCharges M F df n m A ranks cur Q l costs pat charge active newTotals bound) :
    ReconstructedPivotTree M B L R U d e n r pat ps N space parent depth paths lo hi val t A flags l charge := by
  have oldF (j : M.obj) (hit : M.mem j A) : M.mem (M.app r j) F.carrier := by
    obtain ⟨i,im,eq⟩ := bank.rank.onto j hit
    exact ((S.factor.rightRead i im).trans (congrArg (M.app r) eq)) ▸ (S.factor.rightMap.2 _ im).1
  have newF (j : M.obj) (hit : M.mem j A) : M.mem (M.app pat j) F.carrier := by
    obtain ⟨r,_,_,hr,_⟩ := (C.selected j ((bank.read _).mp hit).1 hit).2
    exact hr
  have fSide : F.carrier = L.carrier ∨ F.carrier = R.carrier :=
    side.imp (fun e => congrArg GroupCode.carrier e.1) (fun e => congrArg GroupCode.carrier e.1)
  obtain ⟨roles,unaffected⟩ := ambient_pivot_preserve_roles hn state.tree state.balance.geometry tN
    bank P simple overlap fSide oldF newF
  have nt := ambient_pivot_reconstruct_tree IB hn state.tree state.balance.geometry tN state.rightScan bank P
  have ep := (ambient_pivot_old_endpoint_flags hn state.tree state.balance.geometry tN bank P state.balance.endpoints).1
  exact ⟨nt,state.balance.geometry,roles,
    fun v vN => (state.balance.factor v vN).imp (roles.left v vN) (roles.right v vN),
    ambient_pivot_pair_roles side P C state.paired,unaffected,ep,state.balance.components,state.balance.neighbors,
    ambient_pivot_local_law_iff hn state.tree tN bank P state.balance roles⟩

/-- One certified signed pivot: both original products, literal old node
values, exact factor roles and full ambient budget. The original full
local law on the unchanged flag table is equivalent to the displayed
selected endpoint test; no flag update or future balancing is claimed. -/
theorem ambient_pivot_tree_and_budget {B L R F U : GroupCode M}
    {f g d e df Q n m r q N space parent depth paths lo hi val t A ranks l p costs l' r' c p' q'
      oldTotals oldAmbient i k off cut subscan pivot flags x y : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F df) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N) (im : M.mem i m)
    (V : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (C : M.Map costs n Q) (Old : BudgetTape M costs n Q oldAmbient)
    (slim : ∀ v, M.mem v N → M.app val v = B.id)
    (simple : ∀ j, M.mem j n → M.mem (M.app r j) B.carrier → M.app r j = U.id)
    (overlap : ∀ w, M.mem w L.carrier → M.mem w R.carrier → M.mem w B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' oldTotals)
    (P : SingleFactorPivotBound M F df m l' p' oldTotals i k off cut subscan pivot) :
    ∃ old : Radius M, M.app oldAmbient n = M.ordered old.num old.den ∧
      ∀ bound : Radius M, old.le bound → ¬bound.le old →
        ∃ selectedBound : Radius M, ∃ new newScan activeCharge totals cur patched patchedScan correction charge newAmbient,
          AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' newScan
            patched patchedScan correction ∧
          AmbientSelectedCharges M F df n m A ranks cur Q l costs patched charge activeCharge totals selectedBound ∧
          AmbientSpliceBudget M Q n m cur costs charge oldAmbient newAmbient oldTotals totals bound ∧
          ReconstructedPivotTree M B L R U d e n r patched patchedScan N space parent depth paths lo hi val t A flags l charge ∧
          WordScan U l n p ∧ M.app p n = x ∧ M.app patchedScan n = y := by
  obtain ⟨old,oldRead,go⟩ := ambient_positive_splice_budget IB IF Metric Qprod hn tN im V.tree V.balance.geometry
    slim V.leftScan V.rightWord V.rightScan C Old bank S P
  refine ⟨old,oldRead,?_⟩
  intro bound le lt
  obtain ⟨eps,sel,new,newScan,active,totals,cur,patched,ps,correction,charge,ambient,AP,AC,AB,_,left,right⟩ :=
    go bound le lt
  exact ⟨sel,new,newScan,active,totals,cur,patched,ps,correction,charge,ambient,AP,AC,AB,
    ambient_pivot_tree_from_exact_arms IB hn tN V simple overlap side bank S AP AC,left,V.leftValue,right.trans V.rightValue⟩

end IU16410.DouchaMixed
