import DouchaPivotCoreState16410

/-! A real later pivot on a different locally simple residue. The
old flag-dependent laws do not enter its proof or output telescope. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 96000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem selected_rows_original_arm {U : GroupCode M}
    {B F E n q N space parent depth paths lo hi val t r A m ranks cur new qo qn pat ps corr : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (simple : LocalSimpleAt M B U.id r N depth paths lo hi t)
    (either : E = F ∨ ∀ a, M.mem a E → M.mem a F → M.mem a B)
    (fOld : ∀ j, M.mem j A → M.mem (M.app r j) F)
    (fNew : ∀ j, M.mem j A → M.mem (M.app pat j) F)
    (v : M.obj) (vN : M.mem v N)
    (arm : ∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app r j) E) :
    ∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app pat j) E := by
  intro j res
  have jn := insertion_residue_row hn T vN res
  classical
  by_cases hit : M.mem j A
  · rcases either with e|overlap
    · exact e.symm ▸ fNew j hit
    · obtain ⟨_,r0,nz⟩ := (bank.read _).mp hit
      exact (nz (simple j r0 (overlap _ (arm _ res) (fOld _ hit)))).elim
  · exact (P.unchosen _ jn hit).symm ▸ arm _ res

structure NarrowPivotContinuation (M : ZFCModel.{0}) (B L R U : GroupCode M)
    (d e n Q N space parent depth paths lo hi val x y l r p oldCosts oldTotals
      t pat ps charge totals : M.obj) (bound : Radius M) : Prop where
  state : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y
    l pat p ps charge totals
  roles : OriginalResidueRoles M L.carrier R.carrier r pat N depth paths lo hi
  unaffected : ∀ v, M.mem v N → v ≠ t → ∀ j, NodeResidue M N depth paths lo hi v j →
    M.app pat j = M.app r j ∧ M.app charge j = M.app oldCosts j
  futureSimple : ∀ v, M.mem v N → v ≠ t → LocalSimpleAt M B.carrier U.id r N depth paths lo hi v →
    LocalSimpleAt M B.carrier U.id pat N depth paths lo hi v
  terminal : Terminal M M.omega M.empty M.one n totals bound.num bound.den
  cross : ∃ m cur oldS newS, AmbientSpliceBudget M Q n m cur oldCosts charge oldTotals totals oldS newS bound

theorem narrow_selected_splice_advance {B L R F U : GroupCode M}
    {f g d e df n m Q N space parent depth paths lo hi val x y l r p q costs old t A ranks l' r' c p' q' os i : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F df) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N) (im : M.mem i m)
    (M0 : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' os) :
    ∃ r0 : Radius M, M.app old n = M.ordered r0.num r0.den ∧
      ∀ bound : Radius M, r0.le bound → ¬bound.le r0 →
        ∃ pat ps charge totals, NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
          x y l r p costs old t pat ps charge totals bound := by
  obtain ⟨k,off,cut,subscan,pivot,PB⟩ := same_factor_selected_pivot_bound Metric bank.rank.length im S
  obtain ⟨r0,h0,sp⟩ := ambient_positive_splice_budget IB IF Metric Qprod hn tN im M0.tree M0.geometry
    M0.slim M0.leftScan M0.rightWord M0.rightScan M0.costMap M0.budget bank S PB
  refine ⟨r0,h0,?_⟩
  intro bound h lt
  obtain ⟨eps,sb,new,ns,active,newS,cur,pat,ps,corr,charge,totals,P,C,B0,_,pl,end'⟩ := sp bound h lt
  have absent (v : M.obj) (vn : M.mem v N) (nv : v ≠ t) (j : M.obj)
      (hj : NodeResidue M N depth paths lo hi v j) : ¬M.mem j A := by
    intro hit
    exact nv (selected_row_unique_residue M0.geometry bank tN vn hit hj).symm
  have unaffected (v : M.obj) (vn : M.mem v N) (nv : v ≠ t) (j : M.obj)
      (hj : NodeResidue M N depth paths lo hi v j) : M.app pat j = M.app r j ∧ M.app charge j = M.app costs j := by
    have jn := insertion_residue_row hn M0.tree vn hj
    exact ⟨P.unchosen _ jn (absent v vn nv j hj),C.untouched _ jn (absent v vn nv j hj)⟩
  have fOld (j : M.obj) (hi : M.mem j A) : M.mem (M.app r j) F.carrier := by
    obtain ⟨u,um,eq⟩ := bank.rank.onto j hi
    exact ((S.factor.rightRead u um).trans (congrArg (M.app r) eq)) ▸ (S.factor.rightMap.2 _ um).1
  have fNew (j : M.obj) (hi : M.mem j A) : M.mem (M.app pat j) F.carrier := by
    obtain ⟨rr,_,_,h,_⟩ := (C.selected j ((bank.read j).mp hi).1 hi).2
    exact h
  have boundL : L.carrier = F.carrier ∨
      ∀ a, M.mem a L.carrier → M.mem a F.carrier → M.mem a B.carrier := by
    rcases side with ⟨f,_⟩|⟨f,_⟩
    · exact .inl (congrArg GroupCode.carrier f.symm)
    · exact .inr (fun a h k => overlap a h (f ▸ k))
  have boundR : R.carrier = F.carrier ∨
      ∀ a, M.mem a R.carrier → M.mem a F.carrier → M.mem a B.carrier := by
    rcases side with ⟨f,_⟩|⟨f,_⟩
    · exact .inr (fun a h k => overlap a (f ▸ k) h)
    · exact .inl (congrArg GroupCode.carrier f.symm)
  have role : OriginalResidueRoles M L.carrier R.carrier r pat N depth paths lo hi :=
    ⟨selected_rows_original_arm hn M0.tree bank P simple boundL fOld fNew,
      selected_rows_original_arm hn M0.tree bank P simple boundR fOld fNew⟩
  have next : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l pat p ps charge totals :=
    ⟨M0.leftWord,P.word,pl,P.scan,ambient_pivot_reconstruct_tree IB hn M0.tree M0.geometry tN M0.rightScan bank P,
      M0.geometry,fun v vn => (M0.factors v vn).imp (role.left v vn) (role.right v vn),M0.slim,
      ambient_pivot_pair_roles side P C M0.paired,M0.leftValue,end'.trans M0.rightValue,C.costMap,B0.ambient⟩
  exact ⟨pat,ps,charge,totals,next,role,unaffected,
    fun v vn diff h j res base => (unaffected v vn diff j res).1.trans
      (h j res ((unaffected v vn diff j res).1 ▸ base)),
    B0.terminal,⟨_,_,_,_,B0⟩⟩

/-- On a genuine nonempty unprocessed residue, select actual ranks
and run the checked pivot. All other residues keep their local laws
and prices. No global iteration, endpoint condition or new flag. -/
theorem narrow_next_node_symmetrization {B L R U : GroupCode M}
    {f g h d e n Q N space parent depth paths lo hi val x y l r p q costs old t : M.obj}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (S : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (active : ∃ j, NodeResidue M N depth paths lo hi t j ∧ M.app r j ≠ U.id) :
    ∃ r0 : Radius M, M.app old n = M.ordered r0.num r0.den ∧
      ∀ bound : Radius M, r0.le bound → ¬bound.le r0 →
        ∃ pat ps charge totals, NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
          x y l r p costs old t pat ps charge totals bound := by
  obtain ⟨A,m,ranks,bank,arms⟩ := narrow_signed_node_scans IB IL IR DL DR Qprod hn tN S simple overlap
  obtain ⟨j,ri,nz⟩ := active
  obtain ⟨i,im,_⟩ := bank.rank.onto j ((bank.read j).mpr ⟨insertion_residue_row hn S.tree tN ri,ri,nz⟩)
  rcases arms with ⟨l',r',c,p',q',os,arm⟩ | ⟨l',r',c,p',q',os,arm⟩
  · exact narrow_selected_splice_advance IB IL DL Qprod hn tN im S simple overlap (.inl ⟨rfl,rfl⟩) bank arm
  · exact narrow_selected_splice_advance IB IR DR Qprod hn tN im S simple overlap (.inr ⟨rfl,rfl⟩) bank arm

end IU16410.DouchaMixed
