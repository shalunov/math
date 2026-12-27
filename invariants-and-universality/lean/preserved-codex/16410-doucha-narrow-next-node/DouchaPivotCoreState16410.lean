import DouchaAmbientTreeAndBudget16410

/-! The next-node primitive uses neither endpoints nor a flag table.
Only local simplicity of the actual chosen residue is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 85000000
set_option maxRecDepth 21000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure PivotCoreState (M : ZFCModel.{0}) (B L R U : GroupCode M)
    (d e n Q N space parent depth paths lo hi val x y l r p q costs totals : M.obj) : Prop where
  leftWord : M.Map l n U.carrier
  rightWord : M.Map r n U.carrier
  leftScan : WordScan U l n p
  rightScan : WordScan U r n q
  tree : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val
  geometry : TreeIntervalGeometry M N depth paths lo hi
  factors : ResidueInFactor M L.carrier R.carrier r N depth paths lo hi
  slim : ∀ v, M.mem v N → M.app val v = B.id
  paired : MultipliableTape M L R d e n l r costs
  leftValue : M.app p n = x
  rightValue : M.app q n = y
  costMap : M.Map costs n Q
  budget : BudgetTape M costs n Q totals

def LocalSimpleAt (M : ZFCModel.{0}) (B id r N depth paths lo hi v : M.obj) : Prop :=
  ∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app r j) B → M.app r j = id

theorem pivot_core_of_slim_step {B L R U : GroupCode M}
    {d e n Q N space parent depth paths lo hi val x y l r p q costs totals flags : M.obj}
    (S : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (slim : ∀ v, M.mem v N → M.app val v = B.id)
    (C : M.Map costs n Q) (B0 : BudgetTape M costs n Q totals) :
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals :=
  ⟨S.leftWord,S.rightWord,S.leftScan,S.rightScan,S.tree,S.balance.geometry,S.balance.factor,slim,
    S.paired,S.leftValue,S.rightValue,C,B0⟩

/-- Reuse the checked factor-scan, count cursor, and actual endpoint
readback on the same selected arm; no rebuilding of a balanced tree. -/
theorem narrow_selected_scan_arm {B F U : GroupCode M}
    {f g d n m Q N space parent depth paths lo hi val t A ranks l r q costs : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F d) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (slim : ∀ v, M.mem v N → M.app val v = B.id)
    (W : M.Map l n U.carrier) (R : M.Map r n U.carrier) (S : WordScan U r n q)
    (C : M.Map costs n Q)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (cuts : ∀ i, M.mem i A → SameFactorCut M F d (M.app l i) (M.app r i) (M.app costs i)) :
    ∃ l' r' c p' q' totals, SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p' q' totals := by
  obtain ⟨l',r',c,p',q',totals,V⟩ := selected_factor_scans Metric Qprod bank.rank.length bank.rank.map W R C
    (fun _ hi => ((bank.read _).mp hi).1) cuts
  obtain ⟨cur,C',cu,eq⟩ := selected_right_is_node_value IB IF hn T G tN slim R S bank
    V.rightMap V.rightScan V.rightRead
  have ident : B.id = F.id := (IB.read _ B.unit_mem).symm.trans
    (IB.embed.1.2.1.trans (IF.embed.1.2.1.symm.trans (IF.read _ F.unit_mem)))
  exact ⟨l',r',c,p',q',totals,V,⟨cur,C',cu⟩,eq.trans ((slim _ tN).trans ident)⟩

theorem narrow_signed_node_scans {B L R U : GroupCode M}
    {f g h d e n Q N space parent depth paths lo hi val x y l r p q costs old t : M.obj}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (M0 : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier) :
    ∃ A m ranks, SymRowRoster M U n N depth paths lo hi r t A m ranks ∧
      ((∃ l' r' c p' q' s, SignedSymNodeScans M L d Q n m ranks l r costs l' r' c p' q' s) ∨
      (∃ l' r' c p' q' s, SignedSymNodeScans M R e Q n m ranks l r costs l' r' c p' q' s)) := by
  obtain ⟨A,m,ranks,bank⟩ := sym_row_roster hn M0.tree tN M0.rightWord
  refine ⟨A,m,ranks,bank,?_⟩
  rcases M0.factors t tN with left|right
  · refine .inl (narrow_selected_scan_arm IB IL DL Qprod hn tN M0.tree M0.geometry M0.slim
      M0.leftWord M0.rightWord M0.rightScan M0.costMap bank ?_)
    intro i hi
    obtain ⟨inn,ri,nz⟩ := (bank.read _).mp hi
    exact (M0.paired _ inn).elim id (fun ⟨_,_,_,rR,_⟩ => (nz (simple _ ri (overlap _ (left _ ri) rR))).elim)
  · refine .inr (narrow_selected_scan_arm IB IR DR Qprod hn tN M0.tree M0.geometry M0.slim
      M0.leftWord M0.rightWord M0.rightScan M0.costMap bank ?_)
    intro i hi
    obtain ⟨inn,ri,nz⟩ := (bank.read _).mp hi
    exact (M0.paired _ inn).elim (fun ⟨_,_,_,rL,_⟩ => (nz (simple _ ri (overlap _ rL (right _ ri)))).elim) id

end IU16410.DouchaMixed
