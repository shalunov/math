import DouchaPrefixGaugeMaps16410

/-! The no-exterior singleton of §5.5. The prefix gauge telescopes
at the same old endpoints. All original same-side cut witnesses stay valid. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem two_sided_gauge_cut {F U : GroupCode M} {f d a b x y code : M.obj}
    (I : LiteralInclusion F U f) (D : MetricCuts F d)
    (ha : M.mem a F.carrier) (hb : M.mem b F.carrier)
    (old : SameFactorCut M F d x y code) :
    SameFactorCut M F d (U.prod (U.prod a x) (U.inverse b)) (U.prod (U.prod a y) (U.inverse b)) code := by
  obtain ⟨q,eq,hx,hy,hit⟩ := old
  have ax := I.mul_mem ha hx
  have ay := I.mul_mem ha hy
  have ib := I.inv_mem hb
  refine ⟨q,eq,I.mul_mem ax ib,I.mul_mem ay ib,?_⟩
  exact (designated_cut_iff I.embed I.read D hb ax ay q).1.mp
    ((designated_cut_iff I.embed I.read D ha hx hy q).2.mp hit)

theorem singleton_all_base_prefix_gauge {B L R U : GroupCode M}
    {k f g d e n flags costs N space parent depth paths lo hi x l r p q val : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega)
    (old : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x U.id l r p q val)
    (singleton : ∀ t, M.mem t N → t = M.empty)
    (allBase : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier) :
    ∃ l' r' p' q', SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi
      x U.id l' r' p' q' val ∧
      (∀ i, M.mem i n → M.app l' i =
        U.prod (U.prod (M.app q i) (M.app l i)) (U.inverse (M.app q (M.succ i)))) ∧
      (∀ j, M.mem j (M.succ n) → M.app p' j = U.prod (M.app p j) (U.inverse (M.app q j))) ∧
      ∀ i, M.mem i n → M.app r' i = U.id := by
  have qB := scan_inside_literal_subgroup IB hn old.rightScan allBase
  obtain ⟨a,b,A,B',ar,br⟩ := model_gauge_shift hn old.rightScan.map
  obtain ⟨bi,Bi,bir⟩ := model_word_inverse U B'
  obtain ⟨al,AL,alr⟩ := model_word_multiply U A old.leftWord
  obtain ⟨l',L',lr⟩ := model_word_multiply U AL Bi
  have leftRow (i : M.obj) (in' : M.mem i n) :
      M.app l' i = U.prod (U.prod (M.app q i) (M.app l i)) (U.inverse (M.app q (M.succ i))) := by
    rw [lr _ in',alr _ in',ar _ in',bir _ in',br _ in']
  obtain ⟨qi,QI,qir⟩ := model_word_inverse U old.rightScan.map
  obtain ⟨p',P',pr⟩ := model_word_multiply U old.leftScan.map QI
  have leftScan (j : M.obj) (hj : M.mem j (M.succ n)) :
      M.app p' j = U.prod (M.app p j) (U.inverse (M.app q j)) := by rw [pr _ hj,qir _ hj]
  obtain ⟨r',R',rr⟩ := model_constant_word (n:=n) U.unit_mem
  obtain ⟨q',Q',qr⟩ := model_constant_word (n:=M.succ n) U.unit_mem
  have zero := collapse_zero_bound hn
  have final : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have S : WordScan U l' n p' := by
    refine ⟨P',?_,?_⟩
    · rw [leftScan _ zero,old.leftScan.start,old.rightScan.start,inverse_identity U]
      exact (U.unit_law _ U.unit_mem).1
    · intro i in'
      have it := (M.mem_succ _ _).mpr (.inl in')
      have nt := budget_succ_in_prefix hn in'
      have ai := (old.rightScan.map.2 _ it).1
      have bi := inverse_mem U ((old.rightScan.map.2 _ nt).1)
      have li := (old.leftWord.2 _ in').1
      have xi := (old.leftScan.map.2 _ it).1
      rw [leftScan _ nt,leftScan _ it,leftRow _ in',old.leftScan.step _ in']
      exact ((U.assoc _ _ _ (product_mem U xi (inverse_mem U ai)) (product_mem U ai li) bi).symm.trans
        (congrArg (fun u => U.prod u (U.inverse (M.app q (M.succ i)))) (right_transfer_cancel U ai xi li))).symm
  have T : WordScan U r' n q' := by
    refine ⟨Q',qr _ zero,?_⟩
    intro i h
    rw [qr _ (budget_succ_in_prefix hn h),qr _ ((M.mem_succ _ _).mpr (.inl h)),rr _ h]
    exact (U.unit_law _ U.unit_mem).1.symm
  have tree : InternalEvalTreeCode M U B.carrier n q' N space parent depth paths lo hi val := by
    refine ⟨old.tree.parentCode,old.tree.loMap,old.tree.hiMap,old.tree.valueMap,
      old.tree.rootLo,old.tree.rootHi,old.tree.nonempty_nonroot,?_⟩
    intro t tn
    have eq := singleton t tn
    subst t
    have Eq := old.tree.product M.empty tn
    rw [old.tree.rootLo,old.tree.rootHi,old.rightScan.start,old.rightValue] at Eq
    rw [old.tree.rootLo,old.tree.rootHi,qr _ zero,qr _ final]
    exact Eq
  have balance : EvalLocalLaw M B.carrier L.carrier R.carrier n r' flags N depth paths lo hi := by
    refine ⟨old.balance.geometry,fun t tn bad => (bad (singleton t tn)).elim,?_,
      old.balance.components,old.balance.neighbors⟩
    intro t tn
    have eq : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
    exact .inl (fun i ri => (rr _ (insertion_residue_row hn tree tn ri)).symm ▸ (eq ▸ baseL _ B.unit_mem))
  have tape : MultipliableTape M L R d e n l' r' costs := by
    intro i ni
    have ip := (M.mem_succ _ _).mpr (.inl ni)
    have io := budget_succ_in_prefix hn ni
    have row : U.prod (U.prod (M.app q i) (M.app r i)) (U.inverse (M.app q (M.succ i))) = M.app r' i := by
      rw [← old.rightScan.step _ ni,rr _ ni]
      exact (U.inv_law _ (old.rightScan.map.2 _ io).1).2
    have both := (old.paired i ni).imp
      (two_sided_gauge_cut IL DL (baseL _ (qB _ ip)) (baseL _ (qB _ io)))
      (two_sided_gauge_cut IR DR (baseR _ (qB _ ip)) (baseR _ (qB _ io)))
    rw [row] at both
    exact (leftRow _ ni).symm ▸ both
  refine ⟨l',r',p',q',⟨L',R',S,T,tree,balance,tape,?_,qr _ final⟩,leftRow,leftScan,rr⟩
  rw [leftScan _ final,old.rightValue,inverse_identity U]
  exact (U.unit_law _ (old.leftScan.map.2 _ final).1).2.trans old.leftValue

end IU16410.DouchaMixed
