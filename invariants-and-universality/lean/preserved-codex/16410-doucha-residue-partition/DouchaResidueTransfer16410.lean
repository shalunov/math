import DouchaExecuteDescendingDepths16410

/-! One adjacent transfer strictly inside an actual tree residue.
No endpoint of any node is touched. Both directions preserve the
original geometry and every cut witness and zero the selected row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem residue_neighbors_no_seam {U : GroupCode M}
    {B n q N space parent depth paths lo hi val s t i : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (tn : M.mem t N)
    (ri : NodeResidue M N depth paths lo hi s i)
    (rj : NodeResidue M N depth paths lo hi s (M.succ i)) :
    M.app lo t ≠ M.succ i ∧ M.app hi t ≠ M.succ i := by
  have jN := insertion_residue_row hn T sn rj
  have iN := insertion_residue_row hn T sn ri
  have iω := M.omega_ord.1 _ hn _ iN
  have ij : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
  by_cases tz : t = M.empty
  · subst t
    rw [T.rootLo,T.rootHi]
    exact ⟨(M.succ_ne i).symm,fun eq => not_self M _ (eq.symm ▸ jN)⟩
  have inherit_rule (z y : M.obj) (rz : NodeResidue M N depth paths lo hi s z)
      (ry : NodeResidue M N depth paths lo hi s y) (zt : InNode M lo hi t z) :
      InNode M lo hi t y := by
    rcases G.laminar s t z sn tn rz.1 zt with eq|anc|anc
    · exact eq ▸ ry.1
    · have order := G.strict s t sn tn tz anc
      have tops := M.laws.infinity.1.2 n hn
      have loSω := M.omega_ord.1 _ tops _ (T.loMap.2 _ sn).1
      have hiTω := M.omega_ord.1 _ tops _ (T.hiMap.2 _ tn).1
      exact ⟨M.omega_ord.2.1 _ hiTω _ order.2 _ ry.1.1,
        fun below => ry.1.2 (M.omega_ord.2.1 _ loSω _ order.1 _ below)⟩
    · exact (rz.2 t tn anc zt).elim
  have ne := T.nonempty_nonroot t tn tz
  constructor
  · intro eq
    have inside : InNode M lo hi t (M.succ i) :=
      ⟨eq ▸ ne,fun p => not_self M _ (eq ▸ p)⟩
    exact (inherit_rule _ _ rj ri inside).2 (eq.symm ▸ ij)
  · intro eq
    have inside : InNode M lo hi t i := ⟨eq.symm ▸ ij,?_⟩
    case refine_1 =>
      intro lower
      rcases (M.mem_succ _ _).mp (eq ▸ ne) with lt|same
      · exact not_self M _ (M.omega_ord.2.1 _ iω _ lt _ lower)
      · exact not_self M _ (same ▸ lower)
    exact not_self M _ (eq ▸ (inherit_rule _ _ ri rj inside).1)

structure ResidueTransfer (M : ZFCModel.{0}) (B U : GroupCode M)
    (n i a l r p q val N l' r' p' q' val' : M.obj) : Prop where
  leftPatch : RightWordPatch M U n i a l p l' p'
  rightPatch : RightWordPatch M U n i a r q r' q'
  allNodeValues : ∀ t, M.mem t N → M.app val' t = M.app val t
  baseIff : ∀ t, M.mem t n → (M.mem (M.app r' t) B.carrier ↔ M.mem (M.app r t) B.carrier)

theorem transfer_inside_residue {B L R U : GroupCode M}
    {k f g d e n flags costs N space parent depth paths lo hi x y l r p q val node i a : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (tn : M.mem node N)
    (state : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (ri : NodeResidue M N depth paths lo hi node i)
    (rj : NodeResidue M N depth paths lo hi node (M.succ i))
    (aB : M.mem a B.carrier) :
    ∃ l' r' p' q' val', SlimStepState M B L R U d e n flags costs
      N space parent depth paths lo hi x y l' r' p' q' val' ∧
      ResidueTransfer M B U n i a l r p q val N l' r' p' q' val' := by
  have jN := insertion_residue_row hn state.tree tn rj
  obtain ⟨l',p',LP⟩ := right_word_patch U hn jN (IB.sub _ aB) state.leftWord state.leftScan
  obtain ⟨r',q',RP⟩ := right_word_patch U hn jN (IB.sub _ aB) state.rightWord state.rightScan
  obtain ⟨val',T',read⟩ := right_transfer_value_map B IB.embed IB.read aB jN state.tree state.rightScan RP
  have balance := patch_eval_local_law IB IL IR aB (baseL _ aB) (baseR _ aB)
    hn state.rightWord state.tree RP state.balance
  have paired := patch_multipliable_tape IL IR DL DR (baseL _ aB) (baseR _ aB)
    state.leftWord state.rightWord LP RP state.paired
  refine ⟨l',r',p',q',val',⟨LP.word,RP.word,LP.newScan,RP.newScan,T',balance,paired,
    LP.final.trans state.leftValue,RP.final.trans state.rightValue⟩,⟨LP,RP,?_,?_⟩⟩
  · intro t ht
    obtain ⟨lower,upper⟩ := residue_neighbors_no_seam hn state.tree state.balance.geometry tn ht ri rj
    exact read.unchanged _ ht lower upper
  · exact fun _ ht => patch_word_membership IB aB state.rightWord RP ht

/-- The two actual adjacent base transfers, with row identities read
from the very same old right-hand word and fixed old budget. -/
theorem zero_residue_adjacent {B L R U : GroupCode M}
    {k f g d e n flags costs N space parent depth paths lo hi x y l r p q val node i : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (tn : M.mem node N)
    (state : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (ri : NodeResidue M N depth paths lo hi node i)
    (rj : NodeResidue M N depth paths lo hi node (M.succ i)) :
    (∀ _h : M.mem (M.app r i) B.carrier,
      ∃ l' r' p' q' val', SlimStepState M B L R U d e n flags costs
          N space parent depth paths lo hi x y l' r' p' q' val' ∧
        ResidueTransfer M B U n i (M.app r i) l r p q val N l' r' p' q' val' ∧ M.app r' i = U.id) ∧
    (∀ _h : M.mem (M.app r (M.succ i)) B.carrier,
      ∃ l' r' p' q' val', SlimStepState M B L R U d e n flags costs
          N space parent depth paths lo hi x y l' r' p' q' val' ∧
        ResidueTransfer M B U n i (B.inverse (M.app r (M.succ i))) l r p q val N l' r' p' q' val' ∧
        M.app r' (M.succ i) = U.id) := by
  constructor
  · intro h
    obtain ⟨l',r',p',q',val',S,R⟩ := transfer_inside_residue IB IL IR baseL baseR DL DR hn tn state ri rj h
    exact ⟨l',r',p',q',val',S,R,R.rightPatch.rowHere.trans (U.inv_law _ (IB.sub _ h)).2⟩
  · intro h
    obtain ⟨l',r',p',q',val',S,R⟩ := transfer_inside_residue IB IL IR baseL baseR DL DR hn tn state ri rj (inverse_mem B h)
    exact ⟨l',r',p',q',val',S,R,R.rightPatch.rowAfter.trans
      ((congrArg (fun z => U.prod z (M.app r (M.succ i))) (IB.inv h)).trans (U.inv_law _ (IB.sub _ h)).1)⟩

end IU16410.DouchaMixed

