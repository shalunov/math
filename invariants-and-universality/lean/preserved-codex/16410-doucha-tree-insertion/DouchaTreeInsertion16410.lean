import DouchaEvalTreeCode16410

/-! Append a real leaf to a supplied model-internal interval tree
after lifting its old intervals along the exact one-row collapse.
This does not produce the child tree or assert its global balance. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 11000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

private def NodeAt (M : ZFCModel.{0}) (lo hi i a : M.obj) : Prop :=
  ∃ l h, M.atPair lo i l ∧ M.atPair hi i h ∧ M.mem a h ∧ ¬M.mem a l

private theorem dNodeAt (M : ZFCModel.{0}) (lo hi i a : Nat) :
    M.D (fun s => NodeAt M (s lo) (s hi) (s i) (s a)) := by
  unfold NodeAt
  sets16410

private theorem node_at_iff {m N lo hi i a : M.obj}
    (L : M.Map lo N (M.succ m)) (H : M.Map hi N (M.succ m)) (ni : M.mem i N) :
    NodeAt M lo hi i a ↔ InNode M lo hi i a := by
  constructor
  · rintro ⟨x,y,l,h,inH,outL⟩
    exact ⟨(map_at H h).symm ▸ inH,(map_at L l).symm ▸ outL⟩
  · exact fun h => ⟨_,_,(L.2 _ ni).2,(H.2 _ ni).2,h.1,h.2⟩

/-- Select the greatest node index containing the chosen placeholder
from the actual endpoint graphs. No external node ordering is used. -/
theorem greatest_container (U : GroupCode M) {B m p N space parent depth paths lo hi val a : M.obj}
    (T : InternalEvalTreeCode M U B m p N space parent depth paths lo hi val) (am : M.mem a m) :
    ∃ t, M.mem t N ∧ InNode M lo hi t a ∧
      ∀ v, M.mem v N → InNode M lo hi v a → ¬M.mem t v := by
  classical
  have o : M.mem M.one M.two := (M.mem_succ M.one M.one).mpr (.inr rfl)
  have z : M.mem M.empty M.two := (M.mem_succ M.one M.empty).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  obtain ⟨r,R⟩ := M.relate N M.two (push lo (push hi (push a (push M.empty (M.env M.one)))))
    (fun s => (NodeAt M (s 2) (s 3) (s 0) (s 4) ∧ s 1 = s 6) ∨
      (¬NodeAt M (s 2) (s 3) (s 0) (s 4) ∧ s 1 = s 5))
    (((dNodeAt M 5 6 0 7).both (D.equal M 1 9)).either
      ((dNodeAt M 5 6 0 7).neg.both (D.equal M 1 8)))
  change M.Rel N M.two r (fun i c => (NodeAt M lo hi i a ∧ c = M.one) ∨
    (¬NodeAt M lo hi i a ∧ c = M.empty)) at R
  obtain ⟨g,G,rd⟩ := select R (fun i _ => by
    by_cases h : NodeAt M lo hi i a
    · exact ⟨M.one,o,.inl ⟨h,rfl⟩⟩
    · exact ⟨M.empty,z,.inr ⟨h,rfl⟩⟩)
  have out (i) (h : M.mem i N) :
      OutsideAt M g (M.singleton M.empty) i ↔ InNode M lo hi i a := by
    have bare := outside_at_read (B := M.singleton M.empty) G h
    have oneNot : ¬M.mem M.one (M.singleton M.empty) :=
      fun q => M.succ_ne M.empty (((M.laws.pair_spec _ _ _).mp q).elim id id)
    rcases rd i h with ⟨atNode,e⟩|⟨no,e⟩
    · exact ⟨fun _ => (node_at_iff T.loMap T.hiMap h).mp atNode,fun _ => bare.mpr (e.symm ▸ oneNot)⟩
    · refine ⟨fun out' => ?_,fun y => (no ((node_at_iff T.loMap T.hiMap h).mpr y)).elim⟩
      exact (bare.mp out' (e.symm ▸ (M.laws.pair_spec _ _ _).mpr (.inl rfl))).elim
  have root := T.parentCode.root
  have rootIn : InNode M lo hi M.empty a := by
    unfold InNode
    rw [T.rootLo,T.rootHi]
    exact ⟨am,M.laws.empty_spec _⟩
  have NC := T.parentCode.nodeCount
  obtain ⟨t,Q⟩ := latest_exterior_before NC G ((M.mem_succ _ _).mpr (.inr rfl))
    ⟨M.empty,root,(out _ root).mpr rootIn⟩
  exact ⟨t,Q.1,(out _ Q.1).mp Q.2.1,fun v hv atV lt => Q.2.2 v hv lt ((out _ hv).mpr atV)⟩

private theorem composed_endpoints {n m N lift lo : M.obj}
    (A : M.Map lo N (M.succ m)) (T : M.Map lift (M.succ m) (M.succ n)) :
    ∃ q, M.Map q N (M.succ n) ∧ ∀ i, M.mem i N → M.app q i = M.app lift (M.app lo i) := by
  obtain ⟨r,R⟩ := M.relate N (M.succ n) (push lo (M.env lift))
    (fun x => ∃ t, M.atPair (x 2) (x 0) t ∧ M.atPair (x 3) t (x 1)) (by sets16410)
  change M.Rel N (M.succ n) r (fun i q => ∃ t, M.atPair lo i t ∧ M.atPair lift t q) at R
  obtain ⟨q,Q,read⟩ := select R (fun i hi => ⟨_,(T.2 _ (A.2 i hi).1).1,_,(A.2 _ hi).2,(T.2 _ (A.2 i hi).1).2⟩)
  refine ⟨q,Q,fun i hi => ?_⟩
  obtain ⟨t,x,y⟩ := read i hi
  exact ((congrArg (M.app lift) (map_at A x)).trans (map_at T y)).symm

private theorem old_contains_expanded_iff {n m a b s old next lift u v r : M.obj}
    (hn : M.mem n M.omega) (K : CollapseIndex M n a b m s old next lift)
    (aM : M.mem a m) (fa : M.app lift a = a) (fs : M.app lift (M.succ a) = b)
    (uM : M.mem u (M.succ m)) (vM : M.mem v (M.succ m))
    (rb : M.mem r b) (ra : ¬M.mem r a) :
    (M.mem r (M.app lift v) ∧ ¬M.mem r (M.app lift u)) ↔
      (M.mem a v ∧ ¬M.mem a u) := by
  have sM := M.laws.infinity.1.2 _ K.len
  have nS := M.laws.infinity.1.2 _ hn
  have aa : M.mem a (M.succ m) := (M.mem_succ _ _).mpr (.inl aM)
  have sa : M.mem (M.succ a) (M.succ m) :=
    (M.mem_succ _ _).mpr ((collapse_succ_le K.len aM).elim Or.inr Or.inl)
  have aw := M.omega_ord.1 _ K.len _ aM
  have uw := M.omega_ord.1 _ sM _ uM
  have vw := M.omega_ord.1 _ sM _ vM
  constructor
  · rintro ⟨right,left⟩
    refine ⟨?_,?_⟩
    · rcases M.omega_ord.2.2 _ _ aw vw with e|h|h
      · exact (ra ((congrArg (M.app lift) e.symm |>.trans fa) ▸ right)).elim
      · exact h
      · have h' := fa ▸ (K.order _ _ vM aa).mp h
        have aOld := fa ▸ (K.map.2 _ aa).1
        have aoω := M.omega_ord.1 _ nS _ aOld
        exact (ra (M.omega_ord.2.1 _ aoω _ h' _ right)).elim
    · intro h
      have saLe := collapse_succ_le uw h
      have bLe : b = M.app lift u ∨ M.mem b (M.app lift u) :=
        saLe.elim (fun e => .inl (fs.symm.trans (congrArg (M.app lift) e)))
          (fun e => .inr (fs ▸ (K.order _ _ sa uM).mp e))
      have uOld := (K.map.2 _ uM).1
      have uoω := M.omega_ord.1 _ nS _ uOld
      exact left (bLe.elim (fun e => e ▸ rb) (fun e => M.omega_ord.2.1 _ uoω _ e _ rb))
  · rintro ⟨aV,notU⟩
    refine ⟨?_,?_⟩
    · have bLe := collapse_succ_le vw aV
      have vOld := (K.map.2 _ vM).1
      have voω := M.omega_ord.1 _ nS _ vOld
      exact bLe.elim (fun e => (fs.symm.trans (congrArg (M.app lift) e)) ▸ rb)
        (fun e => M.omega_ord.2.1 _ voω _ (fs ▸ (K.order _ _ sa vM).mp e) _ rb)
    · intro h
      rcases M.omega_ord.2.2 _ _ uw aw with e|lt|gt
      · exact ra ((congrArg (M.app lift) e |>.trans fa) ▸ h)
      · have aOld := fa ▸ (K.map.2 _ aa).1
        have aoω := M.omega_ord.1 _ nS _ aOld
        exact ra (M.omega_ord.2.1 _ aoω _ (fa ▸ (K.order _ _ uM aa).mp lt) _ h)
      · exact notU gt

/-- Exact facts used for the following tree induction. This output is
an insertion on a given child code, not a production of such a code. -/
structure EvalInsertion (M : ZFCModel.{0}) (U : GroupCode M)
    (B n p N space parent depth traces lo hi val : M.obj)
    (space' parent' depth' traces' lo' hi' val' attach a b m lift : M.obj) : Prop where
  code : InternalEvalTreeCode M U B n p (M.succ N) space' parent' depth' traces' lo' hi' val'
  attachIn : M.mem attach N ∧ InNode M lo hi attach a
  oldReads : ∀ t, M.mem t N →
    M.app parent' t = M.app parent t ∧ M.app depth' t = M.app depth t ∧ M.app traces' t = M.app traces t ∧
    M.app lo' t = M.app lift (M.app lo t) ∧ M.app hi' t = M.app lift (M.app hi t) ∧ M.app val' t = M.app val t
  newSpan : M.app parent' N = attach ∧ M.app lo' N = a ∧ M.app hi' N = b
  oldAncestor : ∀ u v, M.mem u N →
    (ProperAncestor M depth' traces' u v ↔ ProperAncestor M depth traces u v)
  freshAncestor : ∀ v, ProperAncestor M depth' traces' N v ↔
    v = attach ∨ ProperAncestor M depth traces attach v
  residueRetained : ∀ t, M.mem t N → ∀ i, M.mem i m → i ≠ a →
    (NodeResidue M (M.succ N) depth' traces' lo' hi' t (M.app lift i) ↔
      NodeResidue M N depth traces lo hi t i)
  expandedResidue : ∀ i, M.mem i b → ¬M.mem i a →
    NodeResidue M (M.succ N) depth' traces' lo' hi' N i ∧
      ∀ t, M.mem t N → ¬NodeResidue M (M.succ N) depth' traces' lo' hi' t i

/-- Actual conditional insertion across one verified contraction:
append a leaf and lift every old interval and value, proving the exact
residue identities. The supplied child shape is read, not manufactured. -/
theorem lift_existing_interval_tree (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after N space parent depth traces lo hi val : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n)) (bv : M.mem v B)
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth traces lo hi val)
    (laminar : ∀ s t i, M.mem s N → M.mem t N → InNode M lo hi s i → InNode M lo hi t i →
      s = t ∨ ProperAncestor M depth traces s t ∨ ProperAncestor M depth traces t s) :
    ∃ space' parent' depth' traces' lo' hi' val' attach,
      EvalInsertion M U B n p N space parent depth traces lo hi val
      space' parent' depth' traces' lo' hi' val' attach a b m lift := by
  obtain ⟨s,old,next,K⟩ := P.index
  obtain ⟨aM,start,finish,fa,fb⟩ := collapse_index_boundaries hn ab bn K
  obtain ⟨attach,atN,atHas,deep⟩ := greatest_container U T aM
  have atDeep (t) (tn : M.mem t N) (inside : InNode M lo hi t a) :
      t = attach ∨ ProperAncestor M depth traces attach t := by
    rcases laminar t attach a tn atN inside atHas with e|h|h
    · exact .inl e
    · exact (deep t tn inside (ancestor_index_lt T.parentCode tn h)).elim
    · exact .inr h
  obtain ⟨space',parent',depth',traces',NT,keep,nParent,_,anc,leafAnc⟩ :=
    append_internal_leaf T.parentCode atN
  obtain ⟨l,L,lr⟩ := composed_endpoints T.loMap K.map
  obtain ⟨h,H,hr⟩ := composed_endpoints T.hiMap K.map
  have aN : M.mem a (M.succ n) := (M.mem_succ _ _).mpr (.inl (collapse_cut_below hn bn ab))
  obtain ⟨lo',LO,LP,la⟩ := append_map L aN
  obtain ⟨hi',HI,HP,hb⟩ := append_map H bn
  obtain ⟨val',V,VP,vv⟩ := append_map T.valueMap bv
  have readL (t) (tn : M.mem t N) : M.app lo' t = M.app lift (M.app lo t) :=
    (map_at LO (LP _ _ (L.2 _ tn).2)).trans (lr t tn)
  have readH (t) (tn : M.mem t N) : M.app hi' t = M.app lift (M.app hi t) :=
    (map_at HI (HP _ _ (H.2 _ tn).2)).trans (hr t tn)
  have readV (t) (tn : M.mem t N) : M.app val' t = M.app val t := map_at V (VP _ _ (T.valueMap.2 _ tn).2)
  have laEq := map_at LO la
  have hbEq := map_at HI hb
  have origProduct : U.prod (M.app p a) v = M.app p b := by
    have atA := (M.mem_succ _ _).mpr (.inl aM)
    have atS := (M.mem_succ _ _).mpr ((collapse_succ_le K.len aM).elim Or.inr Or.inl)
    have eq := P.newScan.step a aM
    rw [P.scanReads _ atS,P.scanReads _ atA,fa,fb,P.placeholder.2.1] at eq
    exact eq.symm
  have newCode : InternalEvalTreeCode M U B n p (M.succ N) space' parent' depth' traces' lo' hi' val' := by
    refine ⟨NT,LO,HI,V,?_,?_,?_,?_⟩
    · rw [readL _ T.parentCode.root,T.rootLo,start]
    · rw [readH _ T.parentCode.root,T.rootHi,finish]
    · intro i ii ne
      rcases (M.mem_succ _ _).mp ii with h|e
      · rw [readL i h,readH i h]
        exact (K.order _ _ (T.loMap.2 _ h).1 (T.hiMap.2 _ h).1).mp (T.nonempty_nonroot i h ne)
      · subst i
        rw [laEq,hbEq]
        exact ab
    · intro i ii
      rcases (M.mem_succ _ _).mp ii with h|e
      · have eq := T.product i h
        rw [P.scanReads _ (T.loMap.2 _ h).1,P.scanReads _ (T.hiMap.2 _ h).1] at eq
        rw [readL i h,readH i h,readV i h]
        exact eq
      · subst i
        rw [laEq,hbEq,map_at V vv]
        exact origProduct
  have inLift (t i) (tn : M.mem t N) (im : M.mem i (M.succ m)) :
      InNode M lo' hi' t (M.app lift i) ↔ InNode M lo hi t i := by
    unfold InNode
    rw [readL t tn,readH t tn,← K.order _ _ im (T.loMap.2 _ tn).1,
      ← K.order _ _ im (T.hiMap.2 _ tn).1]
  have nobody (t) (tn : M.mem t (M.succ N)) : ¬ProperAncestor M depth' traces' t N := by
    intro h
    have bound := ancestor_index_lt NT tn h
    rcases (M.mem_succ _ _).mp tn with inside|eq
    · exact not_self M N (M.omega_ord.2.1 _ T.parentCode.nodeCount _ inside _ bound)
    · exact not_self M N (eq ▸ bound)
  refine ⟨space',parent',depth',traces',lo',hi',val',attach,newCode,⟨atN,atHas⟩,?_,
    ⟨nParent,laEq,hbEq⟩,anc,leafAnc,?_,?_⟩
  · intro t tn
    obtain ⟨pp,dd,rr⟩ := keep t tn
    exact ⟨pp,dd,rr,readL t tn,readH t tn,readV t tn⟩
  · intro t tn i im ne
    have si := (M.mem_succ _ _).mpr (.inl im)
    have never : ¬InNode M lo' hi' N (M.app lift i) := by
      intro h
      obtain ⟨_,side,_,_,_,_⟩ := P.retained i im ne
      unfold InNode at h
      rw [laEq,hbEq] at h
      exact side.elim (fun s => h.2 s) (fun s => s h.1)
    constructor
    · rintro ⟨inOld,subNew⟩
      exact ⟨(inLift t i tn si).mp inOld,fun ch chN chAnc chIn =>
        subNew ch ((M.mem_succ _ _).mpr (.inl chN)) ((anc ch t chN).mpr chAnc) ((inLift ch i chN si).mpr chIn)⟩
    · rintro ⟨inOld,subOld⟩
      refine ⟨(inLift t i tn si).mpr inOld,fun ch chN chAnc chIn => ?_⟩
      rcases (M.mem_succ _ _).mp chN with h|e
      · exact subOld ch h ((anc ch t h).mp chAnc) ((inLift ch i h si).mp chIn)
      · exact never (e ▸ chIn)
  · intro r rb ra
    refine ⟨⟨?_,fun _ chN A _ => nobody _ chN A⟩,?_⟩
    · unfold InNode
      rw [laEq,hbEq]
      exact ⟨rb,ra⟩
    · rintro t tn ⟨atNew,exclude⟩
      unfold InNode at atNew
      rw [readL _ tn,readH _ tn] at atNew
      have inOld : InNode M lo hi t a :=
        (old_contains_expanded_iff hn K aM fa fb (T.loMap.2 _ tn).1 (T.hiMap.2 _ tn).1 rb ra).mp atNew
      have fromLeaf := (leafAnc t).mpr (atDeep t tn inOld)
      apply exclude N ((M.mem_succ _ _).mpr (.inr rfl)) fromLeaf
      unfold InNode
      rw [laEq,hbEq]
      exact ⟨rb,ra⟩

/-- Retained residue facts are tied to the original word, factor tag,
and zero flag reads, not to a relabelled copy. -/
theorem retained_residue_original_labels (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth traces lo hi val space' parent' depth' traces' lo' hi' val' attach t i : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (J : EvalInsertion M U B n p N space parent depth traces lo hi val
      space' parent' depth' traces' lo' hi' val' attach a b m lift)
    (tn : M.mem t N) (im : M.mem i m) (ne : i ≠ a) :
    (NodeResidue M (M.succ N) depth' traces' lo' hi' t (M.app lift i) ↔
      NodeResidue M N depth traces lo hi t i) ∧
    M.app q i = M.app w (M.app lift i) ∧ M.app tag' i = M.app tags (M.app lift i) ∧
      M.app flag' i = M.app flags (M.app lift i) := by
  obtain ⟨_,_,word,tag,flag,_⟩ := P.retained i im ne
  exact ⟨J.residueRetained t tn i im ne,word,tag,flag⟩

end IU16410.DouchaMixed
