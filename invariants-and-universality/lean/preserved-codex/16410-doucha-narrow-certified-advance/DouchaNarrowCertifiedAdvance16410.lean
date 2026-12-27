import DouchaNarrowNextNode16410
import DouchaAmbientCertifiedPivot16410

/-! The stripped next state and certified row payload are read from a
single ambient splice. Rebuild only the flag-free state; do not rebuild
a pivot, assume updated flags, or give a serial edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 96000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem narrow_core_of_certified_splice {B L R F U : GroupCode M}
    {f d e df n m Q N space parent depth paths lo hi val x y l r p q costs old t A ranks
      l' r' c p' q' os new ns active newS cur pat ps corr charge totals : M.obj}
    {selBound bound : Radius M}
    (IB : LiteralInclusion B U f) (hn : M.mem n M.omega) (tN : M.mem t N)
    (M0 : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' os)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' ns pat ps corr)
    (C : AmbientSelectedCharges M F df n m A ranks cur Q l costs pat charge active newS selBound)
    (BT : AmbientSpliceBudget M Q n m cur costs charge old totals os newS bound) :
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l pat p ps charge totals := by
  have fOld (j : M.obj) (hi : M.mem j A) : M.mem (M.app r j) F.carrier := by
    obtain ⟨u,um,eq⟩ := bank.rank.onto j hi
    exact ((S.factor.rightRead u um).trans (congrArg (M.app r) eq)) ▸ (S.factor.rightMap.2 _ um).1
  have fNew (j : M.obj) (hi : M.mem j A) : M.mem (M.app pat j) F.carrier := by
    obtain ⟨_,_,_,h,_⟩ := (C.selected j ((bank.read j).mp hi).1 hi).2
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
  exact ⟨M0.leftWord,P.word,M0.leftScan,P.scan,
    ambient_pivot_reconstruct_tree IB hn M0.tree M0.geometry tN M0.rightScan bank P,
    M0.geometry,fun v vn => (M0.factors v vn).imp (role.left v vn) (role.right v vn),M0.slim,
    ambient_pivot_pair_roles side P C M0.paired,M0.leftValue,P.endRead.trans M0.rightValue,C.costMap,BT.ambient⟩

/-- On the actual supplied selected arm and rank, both the stripped
core and the complete selected-row certificate read the very same
patched word, scan, cost map and ambient budget. -/
theorem narrow_selected_certified_advance {B L R F U : GroupCode M}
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
    ∃ (pivot : M.obj) (r0 sel : Radius M),
      M.app old n = M.ordered r0.num r0.den ∧ M.app os m = M.ordered sel.num sel.den ∧
      ∀ bound : Radius M, r0.le bound → ¬bound.le r0 →
        ∃ eps top selTop : Radius M, ∃ new ns active newS cur pat ps corr charge totals,
          PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l pat p ps charge totals ∧
          PositivePivotBudget M F df m Q i l' p' pivot new ns active newS sel selTop ∧
          AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' ns pat ps corr ∧
          AmbientSelectedCharges M F df n m A ranks cur Q l costs pat charge active newS selTop ∧
          CertifiedSpliceRows M n A (M.app ranks i) l r costs pat charge pivot ∧
          AmbientSpliceBudget M Q n m cur costs charge old totals os newS bound ∧
          r0.sum eps top ∧ sel.sum eps selTop ∧ top.le bound := by
  obtain ⟨k,off,cut,subscan,pivot,PB⟩ := same_factor_selected_pivot_bound Metric bank.rank.length im S
  obtain ⟨r0,sel,h0,hsel,sp⟩ := ambient_certified_positive_splice IB IF Metric Qprod hn tN im M0.tree M0.geometry
    M0.slim M0.leftScan M0.rightWord M0.rightScan M0.costMap M0.budget bank S PB
  refine ⟨pivot,r0,sel,h0,hsel,?_⟩
  intro bound h lt
  obtain ⟨eps,top,selTop,new,ns,active,newS,cur,pat,ps,corr,charge,totals,PC,P,C,Rows,BT,retA,retS,topLe,_,_⟩ :=
    sp bound h lt
  exact ⟨eps,top,selTop,new,ns,active,newS,cur,pat,ps,corr,charge,totals,
    narrow_core_of_certified_splice IB hn tN M0 simple overlap side bank S P C BT,
    PC,P,C,Rows,BT,retA,retS,topLe⟩

end IU16410.DouchaMixed
