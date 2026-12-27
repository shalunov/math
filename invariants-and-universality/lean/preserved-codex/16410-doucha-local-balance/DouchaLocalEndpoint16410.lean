import DouchaTreeInsertion16410

/-! Actual original-row labels and local residue laws preserved by
one checked interval insertion. No global tree induction or cost. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 11000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def EndsZero (M : ZFCModel.{0}) (B w flags lo hi t : M.obj) : Prop :=
  (M.mem (M.app w (M.app lo t)) B → M.app flags (M.app lo t) = M.empty) ∧
  ∀ j, M.app hi t = M.succ j → M.mem (M.app w j) B → M.app flags j = M.empty

def ResidueInFactor (M : ZFCModel.{0}) (L R w N depth trace lo hi : M.obj) : Prop :=
  ∀ t, M.mem t N →
    (∀ i, NodeResidue M N depth trace lo hi t i → M.mem (M.app w i) L) ∨
    (∀ i, NodeResidue M N depth trace lo hi t i → M.mem (M.app w i) R)

/-- The literal predecessor of the lower endpoint, and the half-open
upper endpoint itself, are the two adjoining rows in clause (viii). -/
def ResidueNeighborLaw (M : ZFCModel.{0}) (flags N depth trace lo hi : M.obj) : Prop :=
  ∀ s t, M.mem s N → M.mem t N → ProperAncestor M depth trace s t →
    (∀ i, M.app lo s = M.succ i → NodeResidue M N depth trace lo hi t i →
      M.app flags i ≠ M.empty) ∧
    (NodeResidue M N depth trace lo hi t (M.app hi s) → M.app flags (M.app hi s) ≠ M.empty)

theorem insertion_cut_inj {n a b m s old next lift i j : M.obj}
    (K : CollapseIndex M n a b m s old next lift)
    (hi : M.mem i (M.succ m)) (hj : M.mem j (M.succ m)) (eq : M.app lift i = M.app lift j) :
    i = j := by
  have mw := M.laws.infinity.1.2 _ K.len
  rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ mw _ hi) (M.omega_ord.1 _ mw _ hj) with h|h|h
  · exact h
  · exact (not_self M _ (eq ▸ (K.order _ _ hi hj).mp h)).elim
  · exact (not_self M _ (eq.symm ▸ (K.order _ _ hj hi).mp h)).elim

theorem insertion_predecessor_row {x n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ x) (M.succ n)) : M.mem x n := by
  rcases (M.mem_succ _ _).mp h with y|y
  · exact M.omega_ord.2.1 _ hn _ y _ ((M.mem_succ _ _).mpr (.inr rfl))
  · exact y ▸ (M.mem_succ _ _).mpr (.inr rfl)

theorem insertion_residue_row {U : GroupCode M} {B n p N space parent depth trace lo hi val t i : M.obj}
    (hn : M.mem n M.omega) (T : InternalEvalTreeCode M U B n p N space parent depth trace lo hi val)
    (tn : M.mem t N) (r : NodeResidue M N depth trace lo hi t i) :
    M.mem i n :=
  collapse_cut_below hn (T.hiMap.2 _ tn).1 r.1.1

theorem insertion_no_descendant_of_last {N space parent depth traces t : M.obj}
    (T : InternalParentCode M (M.succ N) space parent depth traces) (nω : M.mem N M.omega)
    (h : M.mem t (M.succ N)) : ¬ProperAncestor M depth traces t N := by
  intro a
  have v := ancestor_index_lt T h a
  rcases (M.mem_succ _ _).mp h with tN|eq
  · exact not_self M _ (M.omega_ord.2.1 _ nω _ tN _ v)
  · exact not_self M _ (eq ▸ v)

/-- The exact lifted endpoints of old nodes cannot hit the
nonzero-labelled base placeholder. The fresh endpoints are read
from the supplied, verified zero bracket. -/
theorem insertion_preserves_endpoint_labels (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth traces lo hi val space' parent' depth' traces' lo' hi' val' attach last : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth traces lo hi val)
    (J : EvalInsertion M U B n p N space parent depth traces lo hi val
      space' parent' depth' traces' lo' hi' val' attach a b m lift)
    (hn : M.mem n M.omega) (bv : M.mem v B)
    (oldEnd : ∀ t, M.mem t N → t ≠ M.empty → EndsZero M B q flag' lo hi t)
    (lastEq : b = M.succ last)
    (firstZero : M.mem (M.app w a) B → M.app flags a = M.empty)
    (lastZero : M.mem (M.app w last) B → M.app flags last = M.empty) :
    ∀ t, M.mem t (M.succ N) → t ≠ M.empty → EndsZero M B w flags lo' hi' t := by
  obtain ⟨s,old,next,K⟩ := P.index
  have bad : ¬ M.app flag' a = M.empty := fun e =>
    M.succ_ne M.empty (P.placeholder.2.2.2.symm.trans e)
  have atBase : M.mem (M.app q a) B := P.placeholder.2.1.symm ▸ bv
  intro t ht nz
  rcases (M.mem_succ _ _).mp ht with tN|eq
  · have side := oldEnd t tN nz
    have rdLo := (J.oldReads t tN).2.2.2.1
    have rdHi := (J.oldReads t tN).2.2.2.2.1
    have loM := collapse_cut_below K.len (T.hiMap.2 _ tN).1 (T.nonempty_nonroot t tN nz)
    have loNe : M.app lo t ≠ a := by
      intro e
      exact bad (e ▸ (side.1 (e.symm ▸ atBase)))
    obtain ⟨_,_,loWord,_,loFlag,_⟩ := P.retained _ loM loNe
    constructor
    · intro h
      rw [rdLo] at h ⊢
      exact loFlag.symm.trans (side.1 (loWord.symm ▸ h))
    · intro j endj base
      have jN := insertion_predecessor_row hn (endj ▸ (J.code.hiMap.2 t ht).1)
      have hw := (T.hiMap.2 t tN).1
      have hiω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ K.len) _ hw
      have hNe := nonempty_set (T.nonempty_nonroot t tN nz)
      obtain ⟨e,_,eh⟩ := (M.pred _ hiω).resolve_left hNe
      have eM := insertion_predecessor_row K.len (eh ▸ hw)
      have en : e ≠ a := by
        intro h
        exact bad (h ▸ (side.2 e eh (h.symm ▸ atBase)))
      obtain ⟨_,_,eqW,_,eqF,eqS⟩ := P.retained e eM en
      have cutEq : M.succ (M.app lift e) = M.succ j :=
        eqS.symm.trans ((congrArg (M.app lift) eh).symm.trans (rdHi.symm.trans endj))
      have exN := (P.retained e eM en).1
      have ex := M.succ_inj (M.omega_ord.1 _ hn _ exN) (M.omega_ord.1 _ hn _ jN) cutEq
      exact (congrArg (M.app flags) ex).symm.trans (eqF.symm.trans (side.2 e eh
        (eqW.symm ▸ (ex.symm ▸ base))))
  · subst t
    have loF := J.newSpan.2.1
    have hiF := J.newSpan.2.2
    constructor
    · intro h
      rw [loF] at h ⊢
      exact firstZero h
    · intro j endj base
      have jN := insertion_predecessor_row hn (endj ▸ (J.code.hiMap.2 _ ht).1)
      have lN := insertion_predecessor_row hn ((hiF.trans lastEq) ▸ (J.code.hiMap.2 _ ht).1)
      have eq := M.succ_inj (M.omega_ord.1 _ hn _ jN) (M.omega_ord.1 _ hn _ lN)
        (endj.symm.trans (hiF.trans lastEq))
      exact eq.symm ▸ (lastZero (eq ▸ base))

/-- One factor still contains every residual row. Retained rows use
the old residue and the exact old word; the fresh leaf uses its
actual full padded window. -/
theorem insertion_preserves_residue_factors (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth traces lo hi val space' parent' depth' traces' lo' hi' val' attach : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (J : EvalInsertion M U B n p N space parent depth traces lo hi val
      space' parent' depth' traces' lo' hi' val' attach a b m lift)
    (hn : M.mem n M.omega)
    (old : ResidueInFactor M L R q N depth traces lo hi)
    (new : (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) L) ∨
           (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) R)) :
    ResidueInFactor M L R w (M.succ N) depth' traces' lo' hi' := by
  classical
  obtain ⟨s,oldOffset,next,K⟩ := P.index
  intro t tn
  rcases (M.mem_succ _ _).mp tn with told|eq
  · have transport (C) (law : ∀ i, NodeResidue M N depth traces lo hi t i → M.mem (M.app q i) C) :
      ∀ i, NodeResidue M (M.succ N) depth' traces' lo' hi' t i → M.mem (M.app w i) C := by
      intro i ri
      have iN := insertion_residue_row hn J.code tn ri
      have side : M.mem i a ∨ ¬M.mem i b := by
        by_cases h : M.mem i a
        · exact .inl h
        · exact .inr (fun b => (J.expandedResidue i b h).2 t told ri)
      obtain ⟨j,jM,ne,eq⟩ := collapse_retained_onto K iN side
      obtain ⟨res,read,_,_⟩ := retained_residue_original_labels U P J told jM ne
      exact (read.trans (congrArg (M.app w) eq)) ▸ law j (res.mp (eq.symm ▸ ri))
    exact (old t told).elim (fun l => .inl (transport _ l)) (fun r => .inr (transport _ r))
  · subst t
    have span (i) (r : NodeResidue M (M.succ N) depth' traces' lo' hi' N i) :
        M.mem i b ∧ ¬M.mem i a := by
      have h := r.1
      unfold InNode at h
      rwa [J.newSpan.2.1,J.newSpan.2.2] at h
    exact new.elim (fun l => .inl (fun i ri => l _ (span i ri).1 (span i ri).2))
      (fun r => .inr (fun i ri => r _ (span i ri).1 (span i ri).2))

/-- Clause (viii) is local: for an old descendant, any neighbor
in an old node's residue has an old retained counterpart; for
the new leaf its two relevant neighbors are the checked padding. -/
theorem insertion_preserves_neighbor_balance (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth traces lo hi val space' parent' depth' traces' lo' hi' val' attach : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth traces lo hi val)
    (J : EvalInsertion M U B n p N space parent depth traces lo hi val
      space' parent' depth' traces' lo' hi' val' attach a b m lift)
    (hn : M.mem n M.omega)
    (leftFlag : ∀ i, a = M.succ i → M.app flags i ≠ M.empty)
    (rightFlag : M.mem b n → M.app flags b ≠ M.empty)
    (old : ResidueNeighborLaw M flag' N depth traces lo hi) :
    ResidueNeighborLaw M flags (M.succ N) depth' traces' lo' hi' := by
  classical
  obtain ⟨s,oo,next,K⟩ := P.index
  intro ch t chN tN ancestor
  rcases (M.mem_succ _ _).mp tN with told|tFresh
  · have recover (i) (ri : NodeResidue M (M.succ N) depth' traces' lo' hi' t i) :
        ∃ j, M.mem j m ∧ NodeResidue M N depth traces lo hi t j ∧
          M.app lift j = i ∧ M.app lift (M.succ j) = M.succ i ∧ M.app flag' j = M.app flags i := by
      have iN := insertion_residue_row hn J.code tN ri
      have side : M.mem i a ∨ ¬M.mem i b := by
        by_cases h : M.mem i a
        · exact .inl h
        · exact .inr (fun b => (J.expandedResidue i b h).2 _ told ri)
      obtain ⟨j,jM,ne,eq⟩ := collapse_retained_onto K iN side
      obtain ⟨_,_,_,_,fl,suc⟩ := P.retained _ jM ne
      exact ⟨j,jM,(J.residueRetained _ told _ jM ne).mp (eq.symm ▸ ri),eq,
        suc.trans (congrArg M.succ eq),fl.trans (congrArg (M.app flags) eq)⟩
    rcases (M.mem_succ _ _).mp chN with chold|chFresh
    · have oa := (J.oldAncestor _ _ chold).mp ancestor
      have oldClause := old ch t chold told oa
      constructor
      · intro i loEq ri
        obtain ⟨j,jM,rj,_,succEq,fl⟩ := recover i ri
        have sj := (M.mem_succ _ _).mpr ((collapse_succ_le K.len jM).elim Or.inr Or.inl)
        have target := (J.oldReads ch chold).2.2.2.1
        have same := succEq.trans (loEq.symm.trans target)
        have k := insertion_cut_inj K sj (T.loMap.2 _ chold).1 same
        exact fun eq => oldClause.1 j k.symm rj (fl.trans eq)
      · intro ri
        obtain ⟨j,jM,rj,e,_,fl⟩ := recover _ ri
        have target := (J.oldReads ch chold).2.2.2.2.1
        have k := insertion_cut_inj K ((M.mem_succ _ _).mpr (.inl jM)) (T.hiMap.2 _ chold).1
          (e.trans target)
        intro h
        exact oldClause.2 (k ▸ rj) (k ▸ (fl.trans h))
    · subst ch
      constructor
      · intro i e _
        exact leftFlag _ (J.newSpan.2.1.symm.trans e)
      · intro r
        have iN := insertion_residue_row hn J.code tN r
        exact J.newSpan.2.2.symm ▸ rightFlag (J.newSpan.2.2 ▸ iN)
  · subst t
    exact (insertion_no_descendant_of_last J.code.parentCode T.parentCode.nodeCount chN ancestor).elim

end IU16410.DouchaMixed
