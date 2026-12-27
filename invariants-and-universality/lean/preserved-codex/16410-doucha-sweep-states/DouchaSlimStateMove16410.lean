import DouchaPatchLocalLaw16410

/-! Complete state change for one legal move of a single depth.
The coded schedule iterates precisely these verified invariants. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option maxRecDepth 13000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure SlimStepState (M : ZFCModel.{0}) (B L R U : GroupCode M)
    (d e n flags costs N space parent depth paths lo hi leftTotal rightTotal l r p q val : M.obj) : Prop where
  leftWord : M.Map l n U.carrier
  rightWord : M.Map r n U.carrier
  leftScan : WordScan U l n p
  rightScan : WordScan U r n q
  tree : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val
  balance : EvalLocalLaw M B.carrier L.carrier R.carrier n r flags N depth paths lo hi
  paired : MultipliableTape M L R d e n l r costs
  leftValue : M.app p n = leftTotal
  rightValue : M.app q n = rightTotal

/-- One exact scheduled move at a real node. The right case uses its
upper cut and old value; the left case uses its lower cut and inverse. -/
theorem slim_state_move {B L R U : GroupCode M}
    {k f g d e n flags costs N space parent depth paths lo hi x y l r p q val node cut a : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (tn : M.mem node N)
    (cost : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (valid : M.mem cut n) (notZero : cut ≠ M.empty)
    (dir : (cut = M.app hi node ∧ a = M.app val node) ∨
           (cut = M.app lo node ∧ a = B.inverse (M.app val node))) :
    ∃ l' r' p' q' val', SlimStepState M B L R U d e n flags costs
      N space parent depth paths lo hi x y l' r' p' q' val' ∧
      NodeValueReadback M B N lo hi val cut a val' ∧ M.app val' node = B.id := by
  have vB := (cost.tree.valueMap.2 _ tn).1
  have aB : M.mem a B.carrier :=
    dir.elim (fun eq => eq.2.symm ▸ vB) (fun eq => eq.2.symm ▸ inverse_mem B vB)
  obtain ⟨i,_,eq⟩ := (M.pred cut (M.omega_ord.1 _ hn _ valid)).resolve_left notZero
  have jN : M.mem (M.succ i) n := eq ▸ valid
  obtain ⟨l',p',LP⟩ := right_word_patch U hn jN (IB.sub _ aB) cost.leftWord cost.leftScan
  obtain ⟨r',q',RP⟩ := right_word_patch U hn jN (IB.sub _ aB) cost.rightWord cost.rightScan
  obtain ⟨val',T',read⟩ := right_transfer_value_map B IB.embed IB.read aB jN cost.tree cost.rightScan RP
  have onCut : NodeValueReadback M B N lo hi val cut a val' := eq.symm ▸ read
  have newBalance := patch_eval_local_law IB IL IR aB (baseL _ aB) (baseR _ aB)
    hn cost.rightWord cost.tree RP cost.balance
  have newPair := patch_multipliable_tape IL IR DL DR (baseL _ aB) (baseR _ aB)
    cost.leftWord cost.rightWord LP RP cost.paired
  refine ⟨l',r',p',q',val',⟨LP.word,RP.word,LP.newScan,RP.newScan,T',newBalance,newPair,
    LP.final.trans cost.leftValue,RP.final.trans cost.rightValue⟩,onCut,?_⟩
  rcases dir with ⟨ce,ae⟩|⟨ce,ae⟩
  · exact (onCut.right node tn ce.symm).trans
      ((congrArg (fun c => B.prod (M.app val node) (B.inverse c)) ae).trans (B.inv_law _ vB).2)
  · exact (onCut.left node tn ce.symm).trans
      ((congrArg (fun c => B.prod c (M.app val node)) ae).trans (B.inv_law _ vB).1)

end IU16410.DouchaMixed

