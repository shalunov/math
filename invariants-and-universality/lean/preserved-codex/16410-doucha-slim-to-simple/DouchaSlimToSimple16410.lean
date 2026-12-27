import DouchaSingletonGauge16410

/-! Actual signed-factor same-model slim to simple conversion. The
checked model-finite sweep handles marked components; the all-base
singleton is the verified prefix gauge, not an extra assumption. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 49000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem singleton_residue_component_whole {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t a b : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (single : ∀ t, M.mem t N → t = M.empty) (tn : M.mem t N)
    (C : ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b) :
    a = M.empty ∧ b = n := by
  have t0 := single t tn
  subst t
  have rootResidue (i : M.obj) (in' : M.mem i n) : NodeResidue M N depth paths lo hi M.empty i := by
    refine ⟨?_,?_⟩
    · unfold InNode
      rw [T.rootLo,T.rootHi]
      exact ⟨in',M.laws.empty_spec _⟩
    · intro d dn anc _
      exact M.laws.empty_spec _ (single d dn ▸ ancestor_index_lt T.parentCode dn anc)
  have right : b = n := ((M.mem_succ _ _).mp C.hiBound).elim
    (fun nb => (C.after (rootResidue _ nb)).elim) id
  have aw := M.omega_ord.1 _ hn _ C.loBound
  rcases M.pred a aw with z|⟨j,_,eq⟩
  · exact ⟨z,right⟩
  · have ja := eq.symm ▸ (M.mem_succ j j).mpr (.inr rfl)
    exact (C.before _ eq (rootResidue _ (M.omega_ord.2.1 _ hn _ C.loBound _ ja))).elim

/-- Every original base row becomes the group identity in the second
column. Every node value, each old cost code and both full products
are unchanged. No arbitrary mixed pair or norm is asserted. -/
theorem slim_to_simple_signed {B L R U : GroupCode M}
    {k f g d e n flags costs Q N space parent depth paths lo hi x l r p q val : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (F : M.Map flags n M.two) (C : M.Map costs n Q)
    (start : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l r p q val)
    (originalFlags : ∀ i, M.mem i n → (M.app flags i = M.empty ↔ M.mem (M.app r i) B.carrier)) :
    ∃ l' r' p' q' val',
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l' r' p' q' val' ∧
      (∀ t, M.mem t N → M.app val' t = M.app val t) ∧
      (∀ i, M.mem i n → (M.mem (M.app r' i) B.carrier ↔ M.mem (M.app r i) B.carrier)) ∧
      ∀ i, M.mem i n → M.mem (M.app r' i) B.carrier → M.app r' i = U.id := by
  classical
  have useMarked (marked : ∀ t, M.mem t N → ∀ a b,
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b →
        ∃ s, M.mem s b ∧ ¬M.mem s a ∧ M.app flags s ≠ M.empty) :
      ∃ l' r' p' q' val',
        SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l' r' p' q' val' ∧
        (∀ t, M.mem t N → M.app val' t = M.app val t) ∧
        (∀ i, M.mem i n → (M.mem (M.app r' i) B.carrier ↔ M.mem (M.app r i) B.carrier)) ∧
        ∀ i, M.mem i n → M.mem (M.app r' i) B.carrier → M.app r' i = U.id := by
    obtain ⟨_,_,_,_,_,_,_,_,_,l',r',p',q',v',_,_,_,_,_,_,state,values,flags',simple⟩ :=
      execute_simple_rows IB IL IR baseL baseR DL DR hn F C start originalFlags marked
    exact ⟨l',r',p',q',v',state,values,fun i hi => (flags' i hi).symm.trans (originalFlags i hi),simple⟩
  by_cases extra : ∃ t, M.mem t N ∧ t ≠ M.empty
  · exact useMarked (start.balance.components extra)
  · have single (t : M.obj) (tn : M.mem t N) : t = M.empty :=
      Classical.byContradiction (fun ne => extra ⟨t,tn,ne⟩)
    by_cases mark : ∃ s, M.mem s n ∧ M.app flags s ≠ M.empty
    · obtain ⟨s,sn,ext⟩ := mark
      apply useMarked
      intro t tn a b c
      obtain ⟨ea,eb⟩ := singleton_residue_component_whole hn start.tree single tn c
      exact ⟨s,eb.symm ▸ sn,fun h => M.laws.empty_spec _ (ea ▸ h),ext⟩
    · have base (i : M.obj) (hi : M.mem i n) : M.mem (M.app r i) B.carrier :=
        (originalFlags _ hi).mp (Classical.byContradiction (fun e => mark ⟨i,hi,e⟩))
      obtain ⟨l',r',p',q',state,_,_,simple⟩ :=
        singleton_all_base_prefix_gauge IB IL IR baseL baseR DL DR hn start single base
      have id : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
      exact ⟨l',r',p',q',val,state,fun _ _ => rfl,
        fun i hi => ⟨fun _ => base _ hi,fun _ => (id.trans (simple i hi).symm) ▸ B.unit_mem⟩,
        fun i hi _ => simple i hi⟩

end IU16410.DouchaMixed
