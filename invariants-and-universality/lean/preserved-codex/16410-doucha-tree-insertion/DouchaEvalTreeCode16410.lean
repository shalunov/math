import DouchaPaddedCollapse16410

/-! Model-internal child-to-root path tables for the concrete interval
tree construction. No global production of evaluation trees is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

/-- Every old row outside the substituted window is the lift of a
unique retained row, not just one of the old coordinate bounds. -/
theorem collapse_retained_onto {n a b m s old next lift t : M.obj}
    (K : CollapseIndex M n a b m s old next lift) (tn : M.mem t n)
    (side : M.mem t a ∨ ¬M.mem t b) :
    ∃ i, M.mem i m ∧ i ≠ a ∧ M.app lift i = t := by
  rcases side with left|right
  · have tl := (M.mem_succ _ _).mpr (.inl left)
    exact ⟨t,K.newEnd ▸ (nat_offset_partition K.newOff K.suffixLen _).mpr (.inl tl),
      fun e => not_self M _ (e ▸ left),K.before _ tl⟩
  · obtain ⟨j,js,ry⟩ := (nat_offset_range K.oldOff K.suffixLen t).mp ⟨K.oldEnd.symm ▸ tn,right⟩
    have jω := M.omega_ord.1 _ K.suffixLen _ js
    have nj := K.newEnd ▸ (nat_offset_order K.newOff jω K.suffixLen).mp js
    have ne : M.app next j ≠ a := fun e => nat_offset_disjoint K.newOff jω
      (e.symm ▸ (M.mem_succ _ _).mpr (.inr rfl))
    exact ⟨_,nj,ne,(K.after j ((M.mem_succ _ _).mpr (.inl js))).trans (map_at K.oldOff.map ry)⟩

/-- The actual path starts at its node and ends at the root. Its
domain is the model successor of the node's recorded depth. -/
structure RootRun (M : ZFCModel.{0}) (N parent node d p : M.obj) : Prop where
  length : M.mem d M.omega
  map : M.Map p (M.succ d) N
  start : M.app p M.empty = node
  stop : M.app p d = M.empty
  step : ∀ i, M.mem i d → M.app p (M.succ i) = M.app parent (M.app p i)

/-- Raw finite parent/depth/trace carrier. In particular ancestry is
read from actual internal traces, not supplied as an arbitrary order. -/
structure InternalParentCode (M : ZFCModel.{0}) (N space parent depth traces : M.obj) : Prop where
  nodeCount : M.mem N M.omega
  root : M.mem M.empty N
  parentMap : M.Map parent N N
  depthMap : M.Map depth N M.omega
  traceMap : M.Map traces N space
  parentRoot : M.app parent M.empty = M.empty
  depthRoot : M.app depth M.empty = M.empty
  parentSmaller : ∀ i, M.mem i N → i ≠ M.empty → M.mem (M.app parent i) i
  depthStep : ∀ i, M.mem i N → i ≠ M.empty → M.app depth i = M.succ (M.app depth (M.app parent i))
  runs : ∀ i, M.mem i N → RootRun M N parent i (M.app depth i) (M.app traces i)

/-- Proper ancestor is exactly a nonzero index in the supplied actual
parent-to-root path of the lower node (child-to-parent orientation). -/
def ProperAncestor (M : ZFCModel.{0}) (depth traces child node : M.obj) : Prop :=
  ∃ i, M.mem i (M.succ (M.app depth child)) ∧ i ≠ M.empty ∧
    M.atPair (M.app traces child) i node

private theorem same_append {A k f g i : M.obj}
    (F : M.Map f k A) (G : M.Map g (M.succ k) A) (pre : Prefix M f g) (hi : M.mem i k) :
    M.app g i = M.app f i := map_at G (pre _ _ (F.2 i hi).2)

private theorem suc_offset (M : ZFCModel.{0}) :
    ∃ o, NatOffset M M.one o ∧ ∀ i, M.mem i M.omega → M.app o i = M.succ i := by
  obtain ⟨o,O⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => s 1 = M.succ (s 0)) (by sets16410)
  obtain ⟨F,r⟩ := O.map (fun i hi => ⟨M.succ i,M.laws.infinity.1.2 _ hi,rfl,fun _ _ e => e⟩)
  refine ⟨o,⟨F,r _ M.laws.infinity.1.1,?_⟩,r⟩
  intro i hi
  exact (r _ (M.laws.infinity.1.2 i hi)).trans (congrArg M.succ (r _ hi)).symm

private theorem union_adjoin (M : ZFCModel.{0}) (Q y : M.obj) :
    ∀ x, M.mem x (M.sUnion (M.pair Q (M.singleton y))) ↔ M.mem x Q ∨ x = y := by
  intro x
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (M.laws.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl h
    · exact .inr (((M.laws.pair_spec _ _ _).mp h).elim id id)
  · rintro (qx|rfl)
    · exact ⟨Q,(M.laws.pair_spec _ _ _).mpr (.inl rfl),qx⟩
    · exact ⟨M.singleton x,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- Append one new leaf. The old runs and parent/depth tables are
literally retained; the new run is the genuine path obtained by
prepending one node to the selected parent's existing run. -/
theorem append_internal_leaf {N space parent depth traces attach : M.obj}
    (Old : InternalParentCode M N space parent depth traces) (hAttach : M.mem attach N) :
    ∃ space' parent' depth' traces',
      InternalParentCode M (M.succ N) space' parent' depth' traces' ∧
      (∀ i, M.mem i N → M.app parent' i = M.app parent i ∧
        M.app depth' i = M.app depth i ∧ M.app traces' i = M.app traces i) ∧
      M.app parent' N = attach ∧ M.app depth' N = M.succ (M.app depth attach) ∧
      (∀ u v, M.mem u N →
        (ProperAncestor M depth' traces' u v ↔ ProperAncestor M depth traces u v)) ∧
      (∀ v, ProperAncestor M depth' traces' N v ↔ v = attach ∨ ProperAncestor M depth traces attach v) := by
  let d := M.app depth attach
  let old := M.app traces attach
  have A := Old.runs attach hAttach
  have Nmem : M.mem N (M.succ N) := (M.mem_succ _ _).mpr (.inr rfl)
  have widen {x} (h : M.mem x N) : M.mem x (M.succ N) := (M.mem_succ _ _).mpr (.inl h)
  have Pwide : M.Map parent N (M.succ N) :=
    ⟨Old.parentMap.1,fun i hi => ⟨widen (Old.parentMap.2 _ hi).1,(Old.parentMap.2 _ hi).2⟩⟩
  obtain ⟨parent',P,PP,pA⟩ := append_map Pwide (widen hAttach)
  obtain ⟨depth',D,DP,dA⟩ := append_map Old.depthMap (M.laws.infinity.1.2 _ A.length)
  have prOld (i) (hi : M.mem i N) : M.app parent' i = M.app parent i := same_append Pwide P PP hi
  have drOld (i) (hi : M.mem i N) : M.app depth' i = M.app depth i := same_append Old.depthMap D DP hi
  have newP : M.app parent' N = attach := map_at P pA
  have newD : M.app depth' N = M.succ d := map_at D dA
  obtain ⟨o,O,offset⟩ := suc_offset M
  obtain ⟨l,L,_,l0⟩ := append_map (empty_map (M.succ N)) Nmem
  have Aw : M.Map old (M.succ d) (M.succ N) :=
    ⟨A.map.1,fun i hi => ⟨widen (A.map.2 i hi).1,(A.map.2 i hi).2⟩⟩
  have dS := M.laws.infinity.1.2 d A.length
  obtain ⟨new,J⟩ := join_maps O dS L Aw
  have newM : M.Map new (M.succ (M.succ d)) (M.succ N) := offset _ dS ▸ J.map
  have zOne : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  have leafStart := (J.left _ zOne).trans (map_at L l0)
  have shiftRead (i) (hi : M.mem i (M.succ d)) : M.app new (M.succ i) = M.app old i :=
    offset i (M.omega_ord.1 _ dS _ hi) ▸ J.right i hi
  have NewRun : RootRun M (M.succ N) parent' N (M.succ d) new := by
    refine ⟨dS,newM,leafStart,(shiftRead d ((M.mem_succ _ _).mpr (.inr rfl))).trans A.stop,?_⟩
    intro i hi
    have iω := M.omega_ord.1 _ dS _ hi
    rcases M.pred i iω with e|⟨j,_,e⟩
    · subst i
      rw [shiftRead M.empty (collapse_zero_bound A.length),leafStart,newP,A.start]
    · subst i
      have jd : M.mem j d := by
        rcases (M.mem_succ _ _).mp hi with h|h
        · exact M.omega_ord.2.1 _ A.length _ h _ ((M.mem_succ _ _).mpr (.inr rfl))
        · exact h ▸ (M.mem_succ _ _).mpr (.inr rfl)
      have jIn := (M.mem_succ _ _).mpr (.inl jd)
      rw [shiftRead _ hi,shiftRead _ jIn,A.step _ jd,prOld _ (A.map.2 _ jIn).1]
  let space' := M.sUnion (M.pair space (M.singleton new))
  have T0 : M.Map traces N space' := ⟨Old.traceMap.1,fun i hi => ⟨
      (union_adjoin M space new _).mpr (.inl (Old.traceMap.2 _ hi).1),(Old.traceMap.2 _ hi).2⟩⟩
  obtain ⟨traces',T,TP,newRead⟩ := append_map T0 ((union_adjoin M space new _).mpr (.inr rfl))
  have oldR (i) (hi : M.mem i N) : M.app traces' i = M.app traces i := same_append T0 T TP hi
  have tEq := map_at T newRead
  have code : InternalParentCode M (M.succ N) space' parent' depth' traces' := by
    refine ⟨M.laws.infinity.1.2 _ Old.nodeCount,widen Old.root,P,D,T,
      (prOld _ Old.root).trans Old.parentRoot,(drOld _ Old.root).trans Old.depthRoot,?_,?_,?_⟩
    · intro i hi nz
      rcases (M.mem_succ _ _).mp hi with h|e
      · rw [prOld _ h]
        exact Old.parentSmaller _ h nz
      · subst i
        rw [newP]
        exact hAttach
    · intro i hi nz
      rcases (M.mem_succ _ _).mp hi with h|e
      · rw [drOld _ h,prOld _ h,drOld _ (Old.parentMap.2 _ h).1]
        exact Old.depthStep _ h nz
      · subst i
        rw [newD,newP,drOld _ hAttach]
    · intro i hi
      rcases (M.mem_succ _ _).mp hi with h|e
      · rw [drOld _ h,oldR _ h]
        have Q := Old.runs i h
        refine ⟨Q.length,⟨Q.map.1,fun t ht => ⟨widen (Q.map.2 _ ht).1,(Q.map.2 _ ht).2⟩⟩,
          Q.start,Q.stop,fun t ht => ?_⟩
        rw [prOld _ (Q.map.2 _ ((M.mem_succ _ _).mpr (.inl ht))).1]
        exact Q.step t ht
      · subst i
        rw [newD,tEq]
        exact NewRun
  refine ⟨space',parent',depth',traces',code,fun i hi => ⟨prOld i hi,drOld i hi,oldR i hi⟩,newP,newD,
    fun u v hu => ?_,fun v => ?_⟩
  · unfold ProperAncestor
    rw [drOld _ hu,oldR _ hu]
  · unfold ProperAncestor
    rw [newD,tEq]
    constructor
    · rintro ⟨i,hi,nz,iv⟩
      have iω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ dS) _ hi
      rcases M.pred i iω with e|⟨j,_,e⟩
      · exact (nz e).elim
      · subst i
        have jIn : M.mem j (M.succ d) := by
          rcases (M.mem_succ _ _).mp hi with h|h
          · exact M.omega_ord.2.1 _ dS _ h _ ((M.mem_succ _ _).mpr (.inr rfl))
          · exact h ▸ (M.mem_succ _ _).mpr (.inr rfl)
        have read : M.app old j = v := (shiftRead j jIn).symm.trans (map_at newM iv)
        by_cases e : j = M.empty
        · exact .inl ((e ▸ read).symm.trans A.start)
        · exact .inr ⟨j,jIn,e,read ▸ (A.map.2 _ jIn).2⟩
    · intro h
      obtain ⟨j,jIn,rd⟩ : ∃ j, M.mem j (M.succ d) ∧ M.app old j = v := by
        rcases h with rfl|⟨j,hi,_,rv⟩
        · exact ⟨M.empty,collapse_zero_bound A.length,A.start⟩
        · exact ⟨j,hi,map_at A.map rv⟩
      have jSi : M.mem (M.succ j) (M.succ (M.succ d)) :=
        (M.mem_succ _ _).mpr ((collapse_succ_le dS jIn).elim Or.inr Or.inl)
      exact ⟨M.succ j,jSi,M.succ_ne _,((shiftRead _ jIn).trans rd) ▸ (newM.2 _ jSi).2⟩

private def ParentBound (M : ZFCModel.{0}) (path node j : M.obj) : Prop :=
  ∀ x, M.atPair path j x → (j = M.empty ∧ x = node) ∨ M.mem x node

/-- Proper ancestors have strictly smaller node indices, proved by
induction along the original internal parent path. -/
theorem ancestor_index_lt {N space parent depth traces u v : M.obj}
    (T : InternalParentCode M N space parent depth traces) (hu : M.mem u N)
    (A : ProperAncestor M depth traces u v) : M.mem v u := by
  classical
  obtain ⟨j,jD,ne,read⟩ := A
  by_cases zero : u = M.empty
  · subst u
    rw [T.depthRoot] at jD
    exact (ne (((M.mem_succ _ _).mp jD).elim (fun bad => (M.laws.empty_spec _ bad).elim) id)).elim
  · let d := M.app depth u
    let path := M.app traces u
    have R := T.runs u hu
    have uω := M.omega_ord.1 _ T.nodeCount _ hu
    have dS := M.laws.infinity.1.2 _ R.length
    have all : ∀ i, M.mem i M.omega → ParentBound M path u i := by
      refine M.induct (push path (push u (M.env M.empty)))
        (fun s => ∀ x, M.atPair (s 1) (s 0) x → (s 0 = s 3 ∧ x = s 2) ∨ M.mem x (s 2))
        (by sets16410) ?_ ?_
      · intro y hit
        exact .inl ⟨rfl,(map_at R.map hit).symm.trans R.start⟩
      · intro i _ step x hit
        change M.atPair path (M.succ i) x at hit
        have bound : M.mem (M.succ i) (M.succ d) := (pair_domain R.map hit).1
        have idom : M.mem i d := by
          rcases (M.mem_succ _ _).mp bound with h|h
          · exact M.omega_ord.2.1 _ R.length _ h _ ((M.mem_succ _ _).mpr (.inr rfl))
          · exact h ▸ (M.mem_succ _ _).mpr (.inr rfl)
        have im := (R.map.2 i ((M.mem_succ _ _).mpr (.inl idom))).1
        have eq := (map_at R.map hit).symm.trans (R.step i idom)
        change (_ ∧ _ ) ∨ M.mem x u
        apply Or.inr
        rcases step _ (R.map.2 i ((M.mem_succ _ _).mpr (.inl idom))).2 with ⟨_,e⟩|h
        · have ee := eq.trans (congrArg (M.app parent) e)
          exact ee.symm ▸ T.parentSmaller u hu zero
        · by_cases e : M.app path i = M.empty
          · have ee := eq.trans ((congrArg (M.app parent) e).trans T.parentRoot)
            exact ee.symm ▸ (e ▸ h)
          · exact eq.symm ▸ M.omega_ord.2.1 _ uω _ h _ (T.parentSmaller _ im e)
    rcases all j (M.omega_ord.1 _ dS _ jD) v read with ⟨e,_⟩|h
    · exact (ne e).elim
    · exact h

/-- Actual coded interval endpoints and literal scan values alongside
the parent/path code. Conditions of balance are not folded into this
data constructor. -/
structure InternalEvalTreeCode (M : ZFCModel.{0}) (U : GroupCode M)
    (B n scan N space parent depth traces lo hi val : M.obj) : Prop where
  parentCode : InternalParentCode M N space parent depth traces
  loMap : M.Map lo N (M.succ n)
  hiMap : M.Map hi N (M.succ n)
  valueMap : M.Map val N B
  rootLo : M.app lo M.empty = M.empty
  rootHi : M.app hi M.empty = n
  nonempty_nonroot : ∀ i, M.mem i N → i ≠ M.empty → M.mem (M.app lo i) (M.app hi i)
  product : ∀ i, M.mem i N →
    U.prod (M.app scan (M.app lo i)) (M.app val i) = M.app scan (M.app hi i)

def InNode (M : ZFCModel.{0}) (lo hi node pos : M.obj) : Prop :=
  M.mem pos (M.app hi node) ∧ ¬M.mem pos (M.app lo node)

def NodeResidue (M : ZFCModel.{0}) (N depth traces lo hi node pos : M.obj) : Prop :=
  InNode M lo hi node pos ∧
    ∀ child, M.mem child N → ProperAncestor M depth traces child node → ¬InNode M lo hi child pos

end IU16410.DouchaMixed
