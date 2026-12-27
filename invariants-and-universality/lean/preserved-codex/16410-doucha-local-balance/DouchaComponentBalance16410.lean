import DouchaLocalEndpoint16410

/-! Maximal contiguous residual components after the verified
one-row substitution. All component endpoints are original model
indices, including at both seams and in the singleton-child case. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

/-- Maximal nonempty half-open interval in the given residue. -/
structure ResidualComponent (M : ZFCModel.{0}) (n : M.obj) (R : M.obj → Prop)
    (lo hi : M.obj) : Prop where
  loBound : M.mem lo n
  hiBound : M.mem hi (M.succ n)
  nonempty : M.mem lo hi
  every : ∀ i, M.mem i hi → ¬M.mem i lo → R i
  before : ∀ i, lo = M.succ i → ¬R i
  after : ¬R hi

/-- Clause (vii), with the literal singleton-tree exception. -/
def ResidueComponentLaw (M : ZFCModel.{0}) (n flags N depth paths lo hi : M.obj) : Prop :=
  (∃ t, M.mem t N ∧ t ≠ M.empty) →
  ∀ t, M.mem t N → ∀ u v,
    ResidualComponent M n (NodeResidue M N depth paths lo hi t) u v →
      ∃ i, M.mem i v ∧ ¬M.mem i u ∧ M.app flags i ≠ M.empty

private theorem reverse_not {a b : M.obj} (hb : M.mem b M.omega) (ab : M.mem a b) :
    ¬M.mem b a := fun r => not_self M b (M.omega_ord.2.1 _ hb _ ab _ r)

private theorem restricted_row_le {x l r : M.obj} (rω : M.mem r M.omega)
    (xl : M.mem x l) (lr : l = r ∨ M.mem l r) : M.mem x r :=
  lr.elim (fun e => e ▸ xl) (fun e => M.omega_ord.2.1 _ rω _ e _ xl)

private theorem member_right_le {x l r : M.obj} (rω : M.mem r M.omega)
    (xl : x = l ∨ M.mem x l) (lr : M.mem l r) : M.mem x r :=
  xl.elim (fun e => e.symm ▸ lr) (fun e => M.omega_ord.2.1 _ rω _ lr _ e)

/-- In a singleton child the only residual component is the whole
word, so a component avoiding the placeholder cannot occur there. -/
private theorem supplied_component_mark (U : GroupCode M)
    {B m p N space parent depth paths lo hi flags t u v a value : M.obj}
    (T : InternalEvalTreeCode M U B m p N space parent depth paths lo hi value)
    (mω : M.mem m M.omega)
    (Bal : ResidueComponentLaw M m flags N depth paths lo hi)
    (tn : M.mem t N) (C : ResidualComponent M m (NodeResidue M N depth paths lo hi t) u v)
    (aM : M.mem a m) (miss : ¬(M.mem a v ∧ ¬M.mem a u)) :
    ∃ i, M.mem i v ∧ ¬M.mem i u ∧ M.app flags i ≠ M.empty := by
  classical
  by_cases extra : ∃ z, M.mem z N ∧ z ≠ M.empty
  · exact Bal extra t tn u v C
  · have root (x) (hx : M.mem x N) : x = M.empty :=
      Classical.byContradiction (fun h => extra ⟨x,hx,h⟩)
    have same := root t tn
    subst t
    have all (x) (xm : M.mem x m) : NodeResidue M N depth paths lo hi M.empty x := by
      constructor
      · unfold InNode
        rw [T.rootLo,T.rootHi]
        exact ⟨xm,M.laws.empty_spec _⟩
      · intro child h anc _
        have eq := root child h
        exact M.laws.empty_spec _ (eq ▸ ancestor_index_lt T.parentCode h anc)
    have sameV : v = m := by
      rcases (M.mem_succ _ _).mp C.hiBound with h|h
      · exact (C.after (all v h)).elim
      · exact h
    have sameU : u = M.empty := by
      have uω := M.omega_ord.1 _ mω _ C.loBound
      rcases M.pred u uω with e|⟨j,_,eu⟩
      · exact e
      · have jm := M.omega_ord.2.1 _ mω _ C.loBound _ (eu.symm ▸ (M.mem_succ _ _).mpr (.inr rfl))
        exact (C.before j eu (all j jm)).elim
    exact (miss ⟨sameV.symm ▸ aM,fun z => M.laws.empty_spec _ (sameU ▸ z)⟩).elim

/-- Check every maximal residual component of the explicit insertion:
fresh interval, either genuine nonzero padding seam, or an exactly
retained maximal component in the contracted tree. -/
theorem insertion_preserves_component_balance (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth paths lo hi val space' parent' depth' paths' lo' hi' val' attach : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth paths lo hi val)
    (J : EvalInsertion M U B n p N space parent depth paths lo hi val
      space' parent' depth' paths' lo' hi' val' attach a b m lift)
    (W : M.Map w n U.carrier)
    (zeroBase : ∀ i, M.mem i n → M.app flags i = M.empty → M.mem (M.app w i) B)
    (exterior : ∃ i, M.mem i b ∧ ¬M.mem i a ∧ OutsideAt M w B i)
    (leftFlag : ∀ i, a = M.succ i → M.app flags i ≠ M.empty)
    (rightFlag : M.mem b n → M.app flags b ≠ M.empty)
    (oldBalance : ResidueComponentLaw M m flag' N depth paths lo hi) :
    ResidueComponentLaw M n flags (M.succ N) depth' paths' lo' hi' := by
  classical
  obtain ⟨s,oo,next,K⟩ := P.index
  obtain ⟨aM,_,endEq,atA,atB⟩ := collapse_index_boundaries hn ab bn K
  have nS := M.laws.infinity.1.2 n hn
  have mS := M.laws.infinity.1.2 m K.len
  have aN := collapse_cut_below hn bn ab
  have aω := M.omega_ord.1 _ hn _ aN
  have bω := M.omega_ord.1 _ nS _ bn
  have aI : M.mem a (M.succ m) := (M.mem_succ _ _).mpr (.inl aM)
  have saI : M.mem (M.succ a) (M.succ m) :=
    (M.mem_succ _ _).mpr ((collapse_succ_le K.len aM).elim Or.inr Or.inl)
  intro _ node nodeIn u r C
  have uω := M.omega_ord.1 _ hn _ C.loBound
  have rω := M.omega_ord.1 _ nS _ C.hiBound
  have atU := C.every u C.nonempty (not_self M u)
  rcases (M.mem_succ _ _).mp nodeIn with oldNode|fresh
  · let Rold := NodeResidue M N depth paths lo hi node
    let Rnew := NodeResidue M (M.succ N) depth' paths' lo' hi' node
    have noneInside (i) (ib : M.mem i b) (ia : ¬M.mem i a) : ¬Rnew i :=
      (J.expandedResidue i ib ia).2 _ oldNode
    have retain (i) (im : M.mem i m) (ne : i ≠ a) :
        (Rnew (M.app lift i) ↔ Rold i) ∧ M.app flag' i = M.app flags (M.app lift i) := by
      obtain ⟨law,_,_,flag⟩ := retained_residue_original_labels U P J oldNode im ne
      exact ⟨law,flag⟩
    by_cases left : M.mem u a
    · have leR : r = a ∨ M.mem r a := by
        rcases M.omega_ord.2.2 _ _ rω aω with e|h|h
        · exact .inl e
        · exact .inr h
        · exact (noneInside a ab (not_self M _) (C.every a h (reverse_not aω left))).elim
      rcases leR with ea|ra
      · have neA := nonempty_set left
        obtain ⟨i,iω,ei⟩ := (M.pred a aω).resolve_left neA
        have ia : M.mem i a := ei.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
        have notBefore : ¬M.mem i u := by
          have uI : M.mem u (M.succ i) := ei ▸ left
          rcases (M.mem_succ _ _).mp uI with ui|e
          · exact reverse_not iω ui
          · exact fun h => not_self M _ (e ▸ h)
        exact ⟨i,ea.symm ▸ ia,notBefore,leftFlag _ ei⟩
      · have liftLeft (i) (ia : M.mem i a) : M.mem i m ∧ M.app lift i = i := by
          have inside := (M.mem_succ _ _).mpr (.inl ia)
          exact ⟨K.newEnd ▸ (nat_offset_partition K.newOff K.suffixLen _).mpr (.inl inside),K.before _ inside⟩
        have sub : ResidualComponent M m Rold u r := by
          refine ⟨(liftLeft _ left).1,(M.mem_succ _ _).mpr (.inl (liftLeft _ ra).1),
            C.nonempty,?_,?_,?_⟩
          · intro i ir iu
            have ia := M.omega_ord.2.1 _ aω _ ra _ ir
            obtain ⟨im,eq⟩ := liftLeft i ia
            exact ((retain i im (fun e => not_self M _ (e ▸ ia))).1).mp (eq.symm ▸ C.every i ir iu)
          · intro i ui ri
            have il := ui.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
            have ia := M.omega_ord.2.1 _ aω _ left _ il
            obtain ⟨im,eq⟩ := liftLeft _ ia
            exact C.before i ui (eq ▸ ((retain i im (fun e => not_self M _ (e ▸ ia))).1).mpr ri)
          · intro hi
            obtain ⟨rm,eq⟩ := liftLeft _ ra
            exact C.after (eq ▸ ((retain r rm (fun e => not_self M _ (e ▸ ra))).1).mpr hi)
        have miss : ¬(M.mem a r ∧ ¬M.mem a u) := fun h => reverse_not aω ra h.1
        obtain ⟨i,ir,iu,nz⟩ := supplied_component_mark U T K.len oldBalance oldNode sub aM miss
        have ia := M.omega_ord.2.1 _ aω _ ra _ ir
        obtain ⟨im,eq⟩ := liftLeft _ ia
        exact ⟨i,ir,iu,fun z => nz (((retain _ im (fun e => not_self M _ (e ▸ ia))).2.trans
          (congrArg (M.app flags) eq)).trans z)⟩
    · have outsideB : ¬M.mem u b := fun h => noneInside u h left atU
      have bLe : b = u ∨ M.mem b u := by
        rcases M.omega_ord.2.2 _ _ bω uω with e|l|l
        · exact .inl e
        · exact .inr l
        · exact (outsideB l).elim
      rcases bLe with e|bu
      · exact ⟨u,C.nonempty,not_self M u,e ▸ rightFlag (e.symm ▸ C.loBound)⟩
      · obtain ⟨x,xm,_,fx⟩ := collapse_retained_onto K C.loBound (.inr outsideB)
        have xI := (M.mem_succ _ _).mpr (.inl xm)
        have bx : M.mem (M.succ a) x :=
          (K.order _ _ saI xI).mpr (atB.symm ▸ (fx.symm ▸ bu))
        have ax := M.omega_ord.2.1 _ (M.omega_ord.1 _ K.len _ xm) _ bx _
          ((M.mem_succ _ _).mpr (.inr rfl))
        have br := M.omega_ord.2.1 _ rω _ C.nonempty _ bu
        have ry : ∃ y, M.mem y (M.succ m) ∧ M.app lift y = r :=
          ((M.mem_succ _ _).mp C.hiBound).elim
            (fun rn => by
              obtain ⟨y,ym,_,fy⟩ := collapse_retained_onto K rn (.inr (reverse_not rω br))
              exact ⟨y,(M.mem_succ _ _).mpr (.inl ym),fy⟩)
            (fun rn => ⟨m,(M.mem_succ _ _).mpr (.inr rfl),endEq.trans rn.symm⟩)
        obtain ⟨y,yI,fy⟩ := ry
        have xy : M.mem x y := (K.order _ _ xI yI).mpr (fx.symm ▸ (fy.symm ▸ C.nonempty))
        have xω := M.omega_ord.1 _ K.len _ xm
        have yω := M.omega_ord.1 _ mS _ yI
        have afterA (i) (iw : M.mem i M.omega) (notLeft : ¬M.mem i x) : M.mem a i := by
          rcases M.omega_ord.2.2 _ _ xω iw with e|h|h
          · exact e ▸ ax
          · exact M.omega_ord.2.1 _ iw _ h _ ax
          · exact (notLeft h).elim
        have sub : ResidualComponent M m Rold x y := by
          refine ⟨xm,yI,xy,?_,?_,?_⟩
          · intro i iy ix
            have im := collapse_cut_below K.len yI iy
            have iI := (M.mem_succ _ _).mpr (.inl im)
            have a_lt := afterA i (M.omega_ord.1 _ K.len _ im) ix
            have ne : i ≠ a := fun e => not_self M _ (e ▸ a_lt)
            have ri : M.mem (M.app lift i) r := fy ▸ (K.order _ _ iI yI).mp iy
            have li : ¬M.mem (M.app lift i) u := fun e => ix ((K.order _ _ iI xI).mpr (fx.symm ▸ e))
            exact (retain i im ne).1.mp (C.every _ ri li)
          · intro i xi res
            have ix : M.mem i x := xi.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
            have im := M.omega_ord.2.1 _ K.len _ xm _ ix
            have ne : i ≠ a := fun e => not_self M _ ((e ▸ xi).symm ▸ bx)
            obtain ⟨_,_,_,_,_,step⟩ := P.retained i im ne
            have eu : u = M.succ (M.app lift i) := fx.symm.trans ((congrArg (M.app lift) xi).trans step)
            exact C.before _ eu ((retain i im ne).1.mpr res)
          · intro h
            have ym := insertion_residue_row K.len T oldNode h
            have aY := M.omega_ord.2.1 _ yω _ xy _ ax
            have ne : y ≠ a := fun e => not_self M _ (e ▸ aY)
            exact C.after (fy ▸ (retain y ym ne).1.mpr h)
        have miss : ¬ (M.mem a y ∧ ¬M.mem a x) := fun h => h.2 ax
        obtain ⟨i,iy,ix,nz⟩ := supplied_component_mark U T K.len oldBalance oldNode sub aM miss
        have im := collapse_cut_below K.len yI iy
        have iI := (M.mem_succ _ _).mpr (.inl im)
        have ai := afterA i (M.omega_ord.1 _ K.len _ im) ix
        have ne : i ≠ a := fun e => not_self M _ (e ▸ ai)
        exact ⟨_,fy ▸ (K.order _ _ iI yI).mp iy,fun e => ix ((K.order _ _ iI xI).mpr (fx.symm ▸ e)),
          fun e => nz ((retain i im ne).2.trans e)⟩
  · subst node
    have actual (i) (ri : NodeResidue M (M.succ N) depth' paths' lo' hi' N i) :
        M.mem i b ∧ ¬M.mem i a := by
      have h := ri.1
      unfold InNode at h
      rwa [J.newSpan.2.1,J.newSpan.2.2] at h
    obtain ⟨ub,ua⟩ := actual u atU
    have sameU : u = a := by
      rcases M.omega_ord.2.2 _ _ uω aω with e|h|lt
      · exact e
      · exact (ua h).elim
      · have neU := nonempty_set lt
        obtain ⟨j,jω,eq⟩ := (M.pred u uω).resolve_left neU
        have jb := M.omega_ord.2.1 _ bω _ ub _ (eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl))
        have ja : ¬M.mem j a := by
          intro h
          rcases (M.mem_succ _ _).mp (eq ▸ lt) with aj|aj
          · exact not_self M j (M.omega_ord.2.1 _ jω _ aj _ h)
          · exact not_self M j (aj ▸ h)
        exact (C.before j eq (J.expandedResidue j jb ja).1).elim
    have sameR : r = b := by
      rcases M.omega_ord.2.2 _ _ rω bω with e|h|h
      · exact e
      · have nr : ¬M.mem r a := by
          exact reverse_not rω (sameU ▸ C.nonempty)
        exact (C.after (J.expandedResidue r h nr).1).elim
      · have nb : ¬M.mem b u := reverse_not bω ub
        exact (not_self M b (actual _ (C.every b h nb)).1).elim
    obtain ⟨i,ib,ia,out⟩ := exterior
    have iN := collapse_cut_below hn bn ib
    refine ⟨i,sameR.symm ▸ ib,sameU.symm ▸ ia,fun e => ?_⟩
    exact (outside_at_read W iN).mp out (zeroBase i iN e)

end IU16410.DouchaMixed
