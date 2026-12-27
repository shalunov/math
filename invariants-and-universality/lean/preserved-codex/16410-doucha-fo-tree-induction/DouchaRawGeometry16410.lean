import DouchaRawTree16410

/-! Graph-only first-order predicates for the actual ancestor,
interval and endpoint conditions on a verified local tree code. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawInNode (M : ZFCModel.{0}) (lo hi node i : M.obj) : Prop :=
  ∃ l h, M.atPair lo node l ∧ M.atPair hi node h ∧ M.mem i h ∧ ¬M.mem i l

theorem dRawInNode (M : ZFCModel.{0}) (lo hi node i : Nat) :
    M.D (fun s => RawInNode M (s lo) (s hi) (s node) (s i)) := by unfold RawInNode; sets16410

theorem raw_in_node_iff {N n lo hi t i : M.obj}
    (L : M.Map lo N (M.succ n)) (H : M.Map hi N (M.succ n)) (tn : M.mem t N) :
    RawInNode M lo hi t i ↔ InNode M lo hi t i := by
  constructor
  · rintro ⟨l,h,rl,rh,ih,il⟩
    exact ⟨(map_at H rh).symm ▸ ih,(map_at L rl).symm ▸ il⟩
  · exact fun h => ⟨_,_,(L.2 _ tn).2,(H.2 _ tn).2,h.1,h.2⟩

def RawAncestor (M : ZFCModel.{0}) (z depth traces child node : M.obj) : Prop :=
  ∃ d top p i, M.atPair depth child d ∧ top = M.succ d ∧ M.atPair traces child p ∧
    M.mem i top ∧ i ≠ z ∧ M.atPair p i node

theorem dRawAncestor (M : ZFCModel.{0}) (z depth traces child node : Nat) :
    M.D (fun s => RawAncestor M (s z) (s depth) (s traces) (s child) (s node)) := by
  unfold RawAncestor
  iterate 4 apply D.some
  exact (D.atPair M (depth+4) (child+4) 3).both ((D.succEq M 2 3).both
    ((D.atPair M (traces+4) (child+4) 1).both ((D.atom M 0 2).both
      ((D.equal M 0 (z+4)).neg.both (D.atPair M 1 0 (node+4))))))

theorem raw_ancestor_iff {N space parent depth traces child node : M.obj}
    (P : InternalParentCode M N space parent depth traces) (hn : M.mem child N) :
    RawAncestor M M.empty depth traces child node ↔ ProperAncestor M depth traces child node := by
  constructor
  · rintro ⟨d,top,p,i,rd,rfl,rp,hi,ne,ip⟩
    have ed := map_at P.depthMap rd
    have ep := map_at P.traceMap rp
    exact ⟨i,ed.symm ▸ hi,ne,ep.symm ▸ ip⟩
  · rintro ⟨i,hi,ne,ip⟩
    exact ⟨_,_,_,i,(P.depthMap.2 _ hn).2,rfl,(P.traceMap.2 _ hn).2,hi,ne,ip⟩

def RawResidue (M : ZFCModel.{0}) (z N depth traces lo hi node i : M.obj) : Prop :=
  RawInNode M lo hi node i ∧
    ∀ c, M.mem c N → RawAncestor M z depth traces c node → ¬RawInNode M lo hi c i

theorem dRawResidue (M : ZFCModel.{0}) (z N depth traces lo hi node i : Nat) :
    M.D (fun s => RawResidue M (s z) (s N) (s depth) (s traces) (s lo) (s hi) (s node) (s i)) := by
  unfold RawResidue
  exact (dRawInNode M lo hi node i).both (D.every ((D.atom M 0 (N+1)).imp
    ((dRawAncestor M (z+1) (depth+1) (traces+1) 0 (node+1)).imp
      (dRawInNode M (lo+1) (hi+1) 0 (i+1)).neg)))

theorem raw_residue_iff (U : GroupCode M)
    {B n scan N space parent depth traces lo hi value t i : M.obj}
    (T : InternalEvalTreeCode M U B n scan N space parent depth traces lo hi value)
    (tn : M.mem t N) :
    RawResidue M M.empty N depth traces lo hi t i ↔ NodeResidue M N depth traces lo hi t i := by
  constructor
  · rintro ⟨inside,exclude⟩
    exact ⟨(raw_in_node_iff T.loMap T.hiMap tn).mp inside,fun c hc ct ci =>
      exclude c hc ((raw_ancestor_iff T.parentCode hc).mpr ct) ((raw_in_node_iff T.loMap T.hiMap hc).mpr ci)⟩
  · rintro ⟨inside,exclude⟩
    exact ⟨(raw_in_node_iff T.loMap T.hiMap tn).mpr inside,fun c hc ct ci =>
      exclude c hc ((raw_ancestor_iff T.parentCode hc).mp ct) ((raw_in_node_iff T.loMap T.hiMap hc).mp ci)⟩

def RawNest (M : ZFCModel.{0}) (lo hi s t : M.obj) : Prop :=
  ∀ l h u v, M.atPair lo s l → M.atPair hi s h → M.atPair lo t u → M.atPair hi t v →
    M.mem u l ∧ M.mem h v

theorem dRawNest (M : ZFCModel.{0}) (lo hi s t : Nat) :
    M.D (fun e => RawNest M (e lo) (e hi) (e s) (e t)) := by
  unfold RawNest
  iterate 4 apply D.every
  exact (D.atPair M (lo+4) (s+4) 3).imp ((D.atPair M (hi+4) (s+4) 2).imp
    ((D.atPair M (lo+4) (t+4) 1).imp ((D.atPair M (hi+4) (t+4) 0).imp
      ((D.atom M 1 3).both (D.atom M 2 0)))))

def RawTreeGeometry (M : ZFCModel.{0}) (z N depth traces lo hi : M.obj) : Prop :=
  (∀ s t i, M.mem s N → M.mem t N → RawInNode M lo hi s i → RawInNode M lo hi t i →
    s = t ∨ RawAncestor M z depth traces s t ∨ RawAncestor M z depth traces t s) ∧
  ∀ s t, M.mem s N → M.mem t N → t ≠ z → RawAncestor M z depth traces s t → RawNest M lo hi s t

theorem dRawTreeGeometry (M : ZFCModel.{0}) (z N depth traces lo hi : Nat) :
    M.D (fun e => RawTreeGeometry M (e z) (e N) (e depth) (e traces) (e lo) (e hi)) := by
  unfold RawTreeGeometry
  apply D.both
  · iterate 3 apply D.every
    exact (D.atom M 2 (N+3)).imp ((D.atom M 1 (N+3)).imp
      ((dRawInNode M (lo+3) (hi+3) 2 0).imp ((dRawInNode M (lo+3) (hi+3) 1 0).imp
      ((D.equal M 2 1).either ((dRawAncestor M (z+3) (depth+3) (traces+3) 2 1).either
        (dRawAncestor M (z+3) (depth+3) (traces+3) 1 2))))))
  · iterate 2 apply D.every
    exact (D.atom M 1 (N+2)).imp ((D.atom M 0 (N+2)).imp ((D.equal M 0 (z+2)).neg.imp
      ((dRawAncestor M (z+2) (depth+2) (traces+2) 1 0).imp (dRawNest M (lo+2) (hi+2) 1 0))))

theorem raw_geometry_iff (U : GroupCode M)
    {B n scan N space parent depth traces lo hi value : M.obj}
    (T : InternalEvalTreeCode M U B n scan N space parent depth traces lo hi value) :
    RawTreeGeometry M M.empty N depth traces lo hi ↔ TreeIntervalGeometry M N depth traces lo hi := by
  have read (s t) (sn : M.mem s N) (tn : M.mem t N) :
      RawNest M lo hi s t ↔ M.mem (M.app lo t) (M.app lo s) ∧ M.mem (M.app hi s) (M.app hi t) := by
    constructor
    · exact fun h => h _ _ _ _ (T.loMap.2 _ sn).2 (T.hiMap.2 _ sn).2 (T.loMap.2 _ tn).2 (T.hiMap.2 _ tn).2
    · intro h l u p q sl su tp tq
      rw [← map_at T.loMap sl,← map_at T.hiMap su,← map_at T.loMap tp,← map_at T.hiMap tq]
      exact h
  constructor
  · rintro ⟨lam,nest⟩
    refine ⟨fun s t i sn tn si ti => ?_,fun s t sn tn ne a => ?_⟩
    · rcases lam _ _ _ sn tn ((raw_in_node_iff T.loMap T.hiMap sn).mpr si)
        ((raw_in_node_iff T.loMap T.hiMap tn).mpr ti) with e|h|h
      · exact .inl e
      · exact .inr (.inl ((raw_ancestor_iff T.parentCode sn).mp h))
      · exact .inr (.inr ((raw_ancestor_iff T.parentCode tn).mp h))
    · exact (read _ _ sn tn).mp (nest _ _ sn tn ne ((raw_ancestor_iff T.parentCode sn).mpr a))
  · intro G
    refine ⟨fun s t i sn tn si ti => ?_,fun s t sn tn ne a => ?_⟩
    · rcases G.laminar _ _ _ sn tn ((raw_in_node_iff T.loMap T.hiMap sn).mp si)
        ((raw_in_node_iff T.loMap T.hiMap tn).mp ti) with e|h|h
      · exact .inl e
      · exact .inr (.inl ((raw_ancestor_iff T.parentCode sn).mpr h))
      · exact .inr (.inr ((raw_ancestor_iff T.parentCode tn).mpr h))
    · exact (read _ _ sn tn).mpr (G.strict _ _ sn tn ne ((raw_ancestor_iff T.parentCode sn).mp a))

def RawZeroAt (M : ZFCModel.{0}) (B w flags z i : M.obj) : Prop :=
  ∀ x, M.atPair w i x → M.mem x B → M.atPair flags i z

theorem dRawZeroAt (M : ZFCModel.{0}) (B w flags z i : Nat) :
    M.D (fun s => RawZeroAt M (s B) (s w) (s flags) (s z) (s i)) := by
  unfold RawZeroAt
  exact D.every ((D.atPair M (w+1) (i+1) 0).imp
    ((D.atom M 0 (B+1)).imp (D.atPair M (flags+1) (i+1) (z+1))))

theorem raw_zero_at_iff {n A B w flags i : M.obj}
    (W : M.Map w n A) (F : M.Map flags n M.two) (in' : M.mem i n) :
    RawZeroAt M B w flags M.empty i ↔
      (M.mem (M.app w i) B → M.app flags i = M.empty) := by
  constructor
  · exact fun h p => map_at F (h _ (W.2 i in').2 p)
  · intro h x read xb
    exact (h ((map_at W read).symm ▸ xb)) ▸ (F.2 i in').2

def RawEnds (M : ZFCModel.{0}) (B w flags z N lo hi : M.obj) : Prop :=
  ∀ t, M.mem t N → t ≠ z → ∀ l h, M.atPair lo t l → M.atPair hi t h →
    RawZeroAt M B w flags z l ∧ ∀ i, h = M.succ i → RawZeroAt M B w flags z i

theorem dRawEnds (M : ZFCModel.{0}) (B w flags z N lo hi : Nat) :
    M.D (fun s => RawEnds M (s B) (s w) (s flags) (s z) (s N) (s lo) (s hi)) := by
  unfold RawEnds
  apply D.every
  apply D.imp (D.atom M 0 (N+1))
  apply D.imp (D.equal M 0 (z+1)).neg
  iterate 2 apply D.every
  exact (D.atPair M (lo+3) 2 1).imp ((D.atPair M (hi+3) 2 0).imp
    ((dRawZeroAt M (B+3) (w+3) (flags+3) (z+3) 1).both
      (D.every ((D.succEq M 1 0).imp (dRawZeroAt M (B+4) (w+4) (flags+4) (z+4) 0)))))

theorem raw_ends_iff (U : GroupCode M) {B n w flags scan N space parent depth traces lo hi value : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier) (F : M.Map flags n M.two)
    (T : InternalEvalTreeCode M U B n scan N space parent depth traces lo hi value) :
    RawEnds M B w flags M.empty N lo hi ↔
      ∀ t, M.mem t N → t ≠ M.empty → EndsZero M B w flags lo hi t := by
  constructor
  · intro H t tn ne
    have h := H t tn ne _ _ (T.loMap.2 _ tn).2 (T.hiMap.2 _ tn).2
    have li := collapse_cut_below hn (T.hiMap.2 _ tn).1 (T.nonempty_nonroot _ tn ne)
    exact ⟨(raw_zero_at_iff W F li).mp h.1,fun i e =>
      (raw_zero_at_iff W F (insertion_predecessor_row hn (e ▸ (T.hiMap.2 _ tn).1))).mp (h.2 i e)⟩
  · intro H t tn ne l h rl rh
    have el := map_at T.loMap rl
    have eh := map_at T.hiMap rh
    subst l h
    have h := H t tn ne
    have li := collapse_cut_below hn (T.hiMap.2 _ tn).1 (T.nonempty_nonroot _ tn ne)
    exact ⟨(raw_zero_at_iff W F li).mpr h.1,fun i e =>
      (raw_zero_at_iff W F (insertion_predecessor_row hn (e ▸ (T.hiMap.2 _ tn).1))).mpr (h.2 i e)⟩

end IU16410.DouchaMixed
