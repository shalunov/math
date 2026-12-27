import DouchaLocalBalance16410

/-! A first-order membership code for the actual interval tree maps.
Application is read only through a verified total graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawRootRun (M : ZFCModel.{0}) (N omega z parent node d path : M.obj) : Prop :=
  ∃ top, M.mem d omega ∧ top = M.succ d ∧ M.Map path top N ∧
    M.atPair path z node ∧ M.atPair path d z ∧
    ∀ j j' x y, M.mem j d → j' = M.succ j → M.atPair path j x → M.atPair path j' y →
      M.atPair parent x y

theorem dRawRootRun (M : ZFCModel.{0}) (N omega z parent node d path : Nat) :
    M.D (fun s => RawRootRun M (s N) (s omega) (s z) (s parent) (s node) (s d) (s path)) := by
  unfold RawRootRun
  sets16410

theorem raw_root_run_iff {N parent node d path : M.obj} (P : M.Map parent N N) :
    RawRootRun M N M.omega M.empty parent node d path ↔ RootRun M N parent node d path := by
  constructor
  · rintro ⟨top,dw,rfl,F,z,fin,step⟩
    refine ⟨dw,F,map_at F z,map_at F fin,fun j hj => ?_⟩
    have jS := (M.mem_succ _ _).mpr (.inl hj)
    have sucS := (M.mem_succ _ _).mpr ((collapse_succ_le dw hj).elim Or.inr Or.inl)
    exact (map_at P (step _ _ _ _ hj rfl (F.2 _ jS).2 (F.2 _ sucS).2)).symm
  · intro R
    refine ⟨_,R.length,rfl,R.map,R.start ▸ (R.map.2 _ (collapse_zero_bound R.length)).2,
      R.stop ▸ (R.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2,?_⟩
    rintro j _ x y hj rfl px py
    have xEq := map_at R.map px
    have yEq := (map_at R.map py).symm.trans (R.step j hj)
    have xy : M.app parent x = y := (congrArg (M.app parent) xEq).symm.trans yEq.symm
    exact xy ▸ (P.2 _ (pair_domain R.map px).2).2

def RawParentCode (M : ZFCModel.{0}) (omega z N space parent depth traces : M.obj) : Prop :=
  M.mem N omega ∧ M.mem z N ∧ M.Map parent N N ∧ M.Map depth N omega ∧ M.Map traces N space ∧
    M.atPair parent z z ∧ M.atPair depth z z ∧
    ∀ node, M.mem node N → ∃ j d e p, M.atPair parent node j ∧ M.atPair depth node d ∧
      M.atPair depth j e ∧ M.atPair traces node p ∧ (node ≠ z → M.mem j node ∧ d = M.succ e) ∧
      RawRootRun M N omega z parent node d p

theorem dRawParentCode (M : ZFCModel.{0}) (omega z N space parent depth traces : Nat) :
    M.D (fun s => RawParentCode M (s omega) (s z) (s N) (s space) (s parent) (s depth) (s traces)) := by
  unfold RawParentCode
  refine (D.atom M N omega).both ((D.atom M z N).both ((D.graph M parent N N).both
    ((D.graph M depth N omega).both ((D.graph M traces N space).both
    ((D.atPair M parent z z).both ((D.atPair M depth z z).both ?_))))))
  apply D.every
  apply D.imp (D.atom M 0 (N+1))
  iterate 4 apply D.some
  exact (D.atPair M (parent+5) 4 3).both ((D.atPair M (depth+5) 4 2).both
    ((D.atPair M (depth+5) 3 1).both ((D.atPair M (traces+5) 4 0).both
    (((D.equal M 4 (z+5)).neg.imp ((D.atom M 3 4).both (D.succEq M 2 1))).both
      (dRawRootRun M (N+5) (omega+5) (z+5) (parent+5) 4 2 0)))))

theorem raw_parent_code_iff {N space parent depth traces : M.obj} :
    RawParentCode M M.omega M.empty N space parent depth traces ↔
      InternalParentCode M N space parent depth traces := by
  constructor
  · rintro ⟨Nw,root,P,D,T,pp,dd,rows⟩
    have data (i) (hi : M.mem i N) :
        (i ≠ M.empty → M.mem (M.app parent i) i ∧ M.app depth i = M.succ (M.app depth (M.app parent i))) ∧
          RootRun M N parent i (M.app depth i) (M.app traces i) := by
      obtain ⟨j,d,e,r,pj,pd,pe,pr,k,S⟩ := rows i hi
      have ej := map_at P pj
      have ed := map_at D pd
      have ep := map_at T pr
      subst j d r
      rw [← map_at D pe] at k
      exact ⟨k,(raw_root_run_iff P).mp S⟩
    exact ⟨Nw,root,P,D,T,map_at P pp,map_at D dd,
      fun i hi h => ((data i hi).1 h).1, fun i hi h => ((data i hi).1 h).2,fun i hi => (data i hi).2⟩
  · intro C
    have pr := (C.parentMap.2 _ C.root).2
    have de := (C.depthMap.2 _ C.root).2
    rw [C.parentRoot] at pr
    rw [C.depthRoot] at de
    refine ⟨C.nodeCount,C.root,C.parentMap,C.depthMap,C.traceMap,pr,de,?_⟩
    intro i hi
    exact ⟨_,_,_,_,(C.parentMap.2 _ hi).2,(C.depthMap.2 _ hi).2,
      (C.depthMap.2 _ (C.parentMap.2 _ hi).1).2,(C.traceMap.2 _ hi).2,
      fun h => ⟨C.parentSmaller i hi h,C.depthStep i hi h⟩,(raw_root_run_iff C.parentMap).mpr (C.runs i hi)⟩

def RawEvalTree (M : ZFCModel.{0})
    (omega z B mul n scan N space parent depth traces lo hi value : M.obj) : Prop :=
  RawParentCode M omega z N space parent depth traces ∧
  ∃ top, top = M.succ n ∧ M.Map lo N top ∧ M.Map hi N top ∧ M.Map value N B ∧
    M.atPair lo z z ∧ M.atPair hi z n ∧
    ∀ i, M.mem i N → ∃ l h v a b, M.atPair lo i l ∧ M.atPair hi i h ∧ M.atPair value i v ∧
      M.atPair scan l a ∧ M.atPair scan h b ∧ (i ≠ z → M.mem l h) ∧
      DouchaRoster.MulValues M mul a v b

theorem dRawEvalTree (M : ZFCModel.{0})
    (omega z B mul n scan N space parent depth traces lo hi value : Nat) :
    M.D (fun s => RawEvalTree M (s omega) (s z) (s B) (s mul) (s n) (s scan) (s N) (s space)
      (s parent) (s depth) (s traces) (s lo) (s hi) (s value)) := by
  unfold RawEvalTree
  apply (dRawParentCode M omega z N space parent depth traces).both
  apply D.some
  refine (D.succEq M 0 (n+1)).both ((D.graph M (lo+1) (N+1) 0).both
    ((D.graph M (hi+1) (N+1) 0).both ((D.graph M (value+1) (N+1) (B+1)).both
    ((D.atPair M (lo+1) (z+1) (z+1)).both ((D.atPair M (hi+1) (z+1) (n+1)).both ?_)))))
  apply D.every
  apply D.imp (D.atom M 0 (N+2))
  iterate 5 apply D.some
  exact (D.atPair M (lo+7) 5 4).both ((D.atPair M (hi+7) 5 3).both
    ((D.atPair M (value+7) 5 2).both ((D.atPair M (scan+7) 4 1).both
    ((D.atPair M (scan+7) 3 0).both (((D.equal M 5 (z+7)).neg.imp (D.atom M 4 3)).both
      (DouchaRoster.dMulValues M (mul+7) 1 2 0))))))

/-- The raw code is not an altered model: its graph-only evaluation
is equivalent to the precise existing Lean tree code. -/
theorem raw_eval_tree_iff (U : GroupCode M)
    {B n w scan N space parent depth traces lo hi value : M.obj}
    (P : WordScan U w n scan) (embed : M.sub B U.carrier) :
    RawEvalTree M M.omega M.empty B U.mul n scan N space parent depth traces lo hi value ↔
      InternalEvalTreeCode M U B n scan N space parent depth traces lo hi value := by
  constructor
  · rintro ⟨PCode,top,rfl,L,H,V,rL,rH,row⟩
    have unpack (i) (iN : M.mem i N) :
        (i ≠ M.empty → M.mem (M.app lo i) (M.app hi i)) ∧
          U.prod (M.app scan (M.app lo i)) (M.app value i) = M.app scan (M.app hi i) := by
      obtain ⟨l,h,v,a,b,lp,hp,vp,pa,pb,span,prod⟩ := row i iN
      have lEq := map_at L lp
      have hEq := map_at H hp
      have vEq := map_at V vp
      have aEq := map_at P.map pa
      have bEq := map_at P.map pb
      subst l h v a b
      exact ⟨span,(DouchaRoster.mul_values_iff U (pair_domain P.map pa).2 (embed _ (V.2 _ iN).1)).mp prod⟩
    exact ⟨raw_parent_code_iff.mp PCode,L,H,V,map_at L rL,map_at H rH,
      fun i hi h => (unpack i hi).1 h,fun i hi => (unpack i hi).2⟩
  · intro T
    have root := T.parentCode.root
    have rl := (T.loMap.2 _ root).2
    have rh := (T.hiMap.2 _ root).2
    rw [T.rootLo] at rl
    rw [T.rootHi] at rh
    refine ⟨raw_parent_code_iff.mpr T.parentCode,_,rfl,T.loMap,T.hiMap,T.valueMap,rl,rh,?_⟩
    intro i hi
    have hL := (T.loMap.2 _ hi).1
    have hH := (T.hiMap.2 _ hi).1
    exact ⟨_,_,_,_,_,(T.loMap.2 _ hi).2,(T.hiMap.2 _ hi).2,(T.valueMap.2 _ hi).2,
      (P.map.2 _ hL).2,(P.map.2 _ hH).2,T.nonempty_nonroot i hi,
      (DouchaRoster.mul_values_iff U (P.map.2 _ hL).1 (embed _ (T.valueMap.2 _ hi).1)).mpr (T.product i hi)⟩

end IU16410.DouchaMixed
