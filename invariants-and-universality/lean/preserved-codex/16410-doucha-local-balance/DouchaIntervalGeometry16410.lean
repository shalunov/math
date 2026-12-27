import DouchaLocalEndpoint16410

/-! Geometry of the actual interval lift. Old intersections reflect
to old cuts, and the fresh interval is strictly inside each of its
nonroot ancestors. No metric or global tree construction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

structure TreeIntervalGeometry (M : ZFCModel.{0}) (N depth traces lo hi : M.obj) : Prop where
  laminar : ∀ s t i, M.mem s N → M.mem t N → InNode M lo hi s i → InNode M lo hi t i →
    s = t ∨ ProperAncestor M depth traces s t ∨ ProperAncestor M depth traces t s
  strict : ∀ s t, M.mem s N → M.mem t N → t ≠ M.empty → ProperAncestor M depth traces s t →
    M.mem (M.app lo t) (M.app lo s) ∧ M.mem (M.app hi s) (M.app hi t)

private theorem old_cut_order {n a b m s oo next lift l h r : M.obj}
    (hn : M.mem n M.omega) (K : CollapseIndex M n a b m s oo next lift)
    (lM : M.mem l (M.succ m)) (hM : M.mem h (M.succ m))
    (rr : M.mem r (M.app lift h)) (rl : ¬M.mem r (M.app lift l)) : M.mem l h := by
  have mw := M.laws.infinity.1.2 _ K.len
  have nw := M.laws.infinity.1.2 _ hn
  rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ mw _ lM) (M.omega_ord.1 _ mw _ hM) with e|lt|gt
  · exact (rl ((congrArg (M.app lift) e.symm) ▸ rr)).elim
  · exact lt
  · have z := (K.order _ _ hM lM).mp gt
    have lw := M.omega_ord.1 _ nw _ (K.map.2 _ lM).1
    exact (rl (M.omega_ord.2.1 _ lw _ z _ rr)).elim

private theorem max_low_witness {N l h L H : M.obj} (nω : M.mem N M.omega)
    (lN : M.mem l N) (LN : M.mem L N)
    (l_h : M.mem l h) (l_H : M.mem l H) (L_h : M.mem L h) (L_H : M.mem L H) :
    ∃ x, M.mem x h ∧ ¬M.mem x l ∧ M.mem x H ∧ ¬M.mem x L := by
  have lw := M.omega_ord.1 _ nω _ lN
  have Lw := M.omega_ord.1 _ nω _ LN
  rcases M.omega_ord.2.2 _ _ lw Lw with e|lt|gt
  · exact ⟨l,l_h,not_self M _,l_H,fun z => not_self M _ (e.symm ▸ z)⟩
  · exact ⟨L,L_h,fun z => not_self M L (M.omega_ord.2.1 _ Lw _ lt _ z),L_H,not_self M _⟩
  · exact ⟨l,l_h,not_self M _,l_H,fun z => not_self M l (M.omega_ord.2.1 _ lw _ gt _ z)⟩

private theorem contains_whole_gap {n a b m s oo next lift l h r : M.obj}
    (hn : M.mem n M.omega) (K : CollapseIndex M n a b m s oo next lift)
    (aM : M.mem a m) (atA : M.app lift a = a) (atB : M.app lift (M.succ a) = b)
    (lM : M.mem l (M.succ m)) (hM : M.mem h (M.succ m))
    (rb : M.mem r b) (ra : ¬M.mem r a) :
    (M.mem r (M.app lift h) ∧ ¬M.mem r (M.app lift l)) ↔
      (M.mem a h ∧ ¬M.mem a l) := by
  have mw := M.laws.infinity.1.2 _ K.len
  have nw := M.laws.infinity.1.2 _ hn
  have aI := (M.mem_succ _ _).mpr (.inl aM)
  have saI := (M.mem_succ _ _).mpr ((collapse_succ_le K.len aM).elim Or.inr Or.inl)
  have right (h) (hM : M.mem h (M.succ m)) (ah : M.mem a h) : M.mem r (M.app lift h) := by
    have hw := M.omega_ord.1 _ mw _ hM
    have h' := M.omega_ord.1 _ nw _ (K.map.2 _ hM).1
    rcases collapse_succ_le hw ah with e|lt
    · exact (atB.symm.trans (congrArg (M.app lift) e)) ▸ rb
    · exact M.omega_ord.2.1 _ h' _ (atB ▸ (K.order _ _ saI hM).mp lt) _ rb
  constructor
  · rintro ⟨rh,rl⟩
    refine ⟨old_cut_order hn K aI hM rh (fun w => ra (atA ▸ w)),?_⟩
    intro aL
    exact rl (right l lM aL)
  · rintro ⟨ah,naL⟩
    refine ⟨right h hM ah,?_⟩
    intro rL
    rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ mw _ lM)
      (M.omega_ord.1 _ K.len _ aM) with eq|lt|gt
    · exact ra ((congrArg (M.app lift) eq |>.trans atA) ▸ rL)
    · have aW := M.omega_ord.1 _ nw _ (K.map.2 _ aI).1
      exact ra (atA ▸ M.omega_ord.2.1 _ aW _ ((K.order _ _ lM aI).mp lt) _ rL)
    · exact naL gt

theorem insertion_preserves_interval_geometry (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth paths lo hi val space' parent' depth' paths' lo' hi' val' attach : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth paths lo hi val)
    (J : EvalInsertion M U B n p N space parent depth paths lo hi val
      space' parent' depth' paths' lo' hi' val' attach a b m lift)
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (vb : M.mem v B)
    (oldGeometry : TreeIntervalGeometry M N depth paths lo hi)
    (oldEndpoints : ∀ t, M.mem t N → t ≠ M.empty → EndsZero M B q flag' lo hi t) :
    TreeIntervalGeometry M (M.succ N) depth' paths' lo' hi' := by
  classical
  obtain ⟨s,oo,next,K⟩ := P.index
  obtain ⟨aM,_,_,atA,atB⟩ := collapse_index_boundaries hn ab bn K
  have mw := M.laws.infinity.1.2 _ K.len
  have aI : M.mem a (M.succ m) := (M.mem_succ _ _).mpr (.inl aM)
  have saI : M.mem (M.succ a) (M.succ m) :=
    (M.mem_succ _ _).mpr ((collapse_succ_le K.len aM).elim Or.inr Or.inl)
  have aw := M.omega_ord.1 _ K.len _ aM
  have readL (t) (tn : M.mem t N) : M.app lo' t = M.app lift (M.app lo t) :=
    (J.oldReads _ tn).2.2.2.1
  have readH (t) (tn : M.mem t N) : M.app hi' t = M.app lift (M.app hi t) :=
    (J.oldReads _ tn).2.2.2.2.1
  have exp (t r) (tn : M.mem t N) (rb : M.mem r b) (ra : ¬M.mem r a) :
      InNode M lo' hi' t r ↔ InNode M lo hi t a := by
    unfold InNode
    rw [readL _ tn,readH _ tn]
    exact contains_whole_gap hn K aM atA atB (T.loMap.2 _ tn).1 (T.hiMap.2 _ tn).1 rb ra
  obtain ⟨deep,deepN,deepA,last⟩ := greatest_container U T aM
  have deepAnc : ProperAncestor M depth' paths' N deep := by
    apply Classical.byContradiction
    intro no
    have inside := (exp deep a deepN ab (not_self M _)).mpr deepA
    have residual : NodeResidue M (M.succ N) depth' paths' lo' hi' deep a := by
      refine ⟨inside,fun t ht td atT => ?_⟩
      rcases (M.mem_succ _ _).mp ht with tn|e
      · have old := (J.oldAncestor t deep tn).mp td
        exact last t tn ((exp _ _ tn ab (not_self M _)).mp atT) (ancestor_index_lt T.parentCode tn old)
      · exact no (e ▸ td)
    exact (J.expandedResidue a ab (not_self M _)).2 deep deepN residual
  have deepEq : attach = deep := by
    rcases (J.freshAncestor _).mp deepAnc with e|h
    · exact e.symm
    · exact (last attach J.attachIn.1 J.attachIn.2 (ancestor_index_lt T.parentCode J.attachIn.1 h)).elim
  have ancOfFresh (t) (tn : M.mem t N) (ta : InNode M lo hi t a) :
      ProperAncestor M depth' paths' N t := by
    apply (J.freshAncestor _).mpr
    rcases oldGeometry.laminar t deep a tn deepN ta deepA with e|h|h
    · exact .inl (e.trans deepEq.symm)
    · exact (last t tn ta (ancestor_index_lt T.parentCode tn h)).elim
    · exact .inr (deepEq.symm ▸ h)
  have oldSpan (x y r) (xN : M.mem x N) (yN : M.mem y N)
      (xr : InNode M lo' hi' x r) (yr : InNode M lo' hi' y r) :
      x = y ∨ ProperAncestor M depth' paths' x y ∨ ProperAncestor M depth' paths' y x := by
    unfold InNode at xr yr
    rw [readL _ xN,readH _ xN] at xr
    rw [readL _ yN,readH _ yN] at yr
    have lh (j k) (jN : M.mem j N) (kN : M.mem k N) (right : M.mem r (M.app lift (M.app hi k)))
        (left : ¬M.mem r (M.app lift (M.app lo j))) : M.mem (M.app lo j) (M.app hi k) :=
      old_cut_order hn K (T.loMap.2 _ jN).1 (T.hiMap.2 _ kN).1 right left
    obtain ⟨i,ix,nx,iy,ny⟩ := max_low_witness mw (T.loMap.2 _ xN).1 (T.loMap.2 _ yN).1
      (lh x x xN xN xr.1 xr.2) (lh x y xN yN yr.1 xr.2)
      (lh y x yN xN xr.1 yr.2) (lh y y yN yN yr.1 yr.2)
    rcases oldGeometry.laminar x y i xN yN ⟨ix,nx⟩ ⟨iy,ny⟩ with e|h|h
    · exact .inl e
    · exact .inr (.inl ((J.oldAncestor _ _ xN).mpr h))
    · exact .inr (.inr ((J.oldAncestor _ _ yN).mpr h))
  have leafOverlap (t r) (tn : M.mem t N) (tr : InNode M lo' hi' t r)
      (lr : InNode M lo' hi' N r) : ProperAncestor M depth' paths' N t := by
    unfold InNode at lr
    rw [J.newSpan.2.1,J.newSpan.2.2] at lr
    exact ancOfFresh t tn ((exp t r tn lr.1 lr.2).mp tr)
  constructor
  · intro x y r xN yN xr yr
    rcases (M.mem_succ _ _).mp xN with h|e
    · rcases (M.mem_succ _ _).mp yN with h'|e'
      · exact oldSpan x y r h h' xr yr
      · subst y
        exact .inr (.inr (leafOverlap _ _ h xr yr))
    · subst x
      rcases (M.mem_succ _ _).mp yN with h|e
      · exact .inr (.inl (leafOverlap _ _ h yr xr))
      · exact .inl e.symm
  · intro x y xN yN notRoot ancestor
    rcases (M.mem_succ _ _).mp yN with yold|yf
    · rcases (M.mem_succ _ _).mp xN with xold|xf
      · obtain ⟨l,h⟩ := oldGeometry.strict _ _ xold yold notRoot ((J.oldAncestor _ _ xold).mp ancestor)
        rw [readL _ yold,readL _ xold,readH _ xold,readH _ yold]
        exact ⟨(K.order _ _ (T.loMap.2 _ yold).1 (T.loMap.2 _ xold).1).mp l,
          (K.order _ _ (T.hiMap.2 _ xold).1 (T.hiMap.2 _ yold).1).mp h⟩
      · subst x
        have inside : InNode M lo hi y a := by
          rcases (J.freshAncestor _).mp ancestor with e|h
          · exact e ▸ J.attachIn.2
          · obtain ⟨l,r⟩ := oldGeometry.strict _ _ J.attachIn.1 yold notRoot h
            have hiω := M.omega_ord.1 _ mw _ (T.hiMap.2 _ yold).1
            have loω := M.omega_ord.1 _ mw _ (T.loMap.2 _ J.attachIn.1).1
            exact ⟨M.omega_ord.2.1 _ hiω _ r _ J.attachIn.2.1,
              fun g => J.attachIn.2.2 (M.omega_ord.2.1 _ loω _ l _ g)⟩
        have vb' := P.placeholder.2.1.symm ▸ vb
        have notzero : M.app flag' a ≠ M.empty := fun h =>
          M.succ_ne M.empty (P.placeholder.2.2.2.symm.trans h)
        have loLt : M.mem (M.app lo y) a := by
          rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ mw _ (T.loMap.2 _ yold).1) aw with e|l|g
          · have endLaw := (oldEndpoints y yold notRoot).1
            rw [e] at endLaw
            exact (notzero (endLaw vb')).elim
          · exact l
          · exact (inside.2 g).elim
        have hiLt : M.mem (M.succ a) (M.app hi y) := by
          have hiω := M.omega_ord.1 _ mw _ (T.hiMap.2 _ yold).1
          rcases collapse_succ_le hiω inside.1 with e|lt
          · exact (notzero ((oldEndpoints y yold notRoot).2 a e.symm vb')).elim
          · exact lt
        rw [J.newSpan.2.1,J.newSpan.2.2,readL _ yold,readH _ yold,← atA,← atB]
        exact ⟨(K.order _ _ (T.loMap.2 _ yold).1 aI).mp loLt,
          (K.order _ _ saI (T.hiMap.2 _ yold).1).mp hiLt⟩
    · subst y
      exact (insertion_no_descendant_of_last J.code.parentCode T.parentCode.nodeCount xN ancestor).elim

end IU16410.DouchaMixed
