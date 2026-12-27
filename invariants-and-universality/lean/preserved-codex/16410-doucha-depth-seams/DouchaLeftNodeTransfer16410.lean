import DouchaRightEndpointValues16410

/-! A left transfer at a genuine nonzero lower cut is the already
checked right transfer by the inverse of the selected base value. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

/-- This handles intervals meeting the last cut too. Only the lower
cut must have a predecessor; there is no assumption on the upper cut. -/
theorem left_transfer_tree_node (G : GroupCode M) {L R U : GroupCode M}
    {Q f g k d h Cross n l r p q costs sums top rn rd
      N space parent depth paths lo hi val node : M.obj}
    (tree : InternalEvalTreeCode M U G.carrier n q N space parent depth paths lo hi val)
    (tn : M.mem node N) (nonroot : node ≠ M.empty) (notZero : M.app lo node ≠ M.empty)
    (baseEmb : Embedding G U k) (baseLit : ∀ x, M.mem x G.carrier → M.app k x = x)
    (baseL : M.sub G.carrier L.carrier) (baseR : M.sub G.carrier R.carrier)
    (lEmb : Embedding L U f) (lLit : ∀ x, M.mem x L.carrier → M.app f x = x)
    (rEmb : Embedding R U g) (rLit : ∀ x, M.mem x R.carrier → M.app g x = x)
    (lMetric : MetricCuts L d) (rMetric : MetricCuts R h)
    (hn : M.mem n M.omega) (WL : M.Map l n U.carrier) (WR : M.Map r n U.carrier)
    (P : WordScan U l n p) (S : WordScan U r n q) (E : M.Map costs n Q)
    (rows : AllRows M M.omega M.empty L.carrier R.carrier f g d h Cross n l r costs)
    (same : ∀ t, (M.app lo node = M.succ t ∨ t = M.app lo node) →
      SameFactorCut M L d (M.app l t) (M.app r t) (M.app costs t) ∨
      SameFactorCut M R h (M.app l t) (M.app r t) (M.app costs t))
    (tape : TapeCode M M.omega M.empty M.one Q n top costs sums)
    (bound : IsRadius M M.omega M.empty rn rd)
    (last : Terminal M M.omega M.empty M.one n sums rn rd) :
    ∃ i l' r' p' q' new,
      M.app lo node = M.succ i ∧
      RightWordPatch M U n i (G.inverse (M.app val node)) l p l' p' ∧
      RightWordPatch M U n i (G.inverse (M.app val node)) r q r' q' ∧
      AllRows M M.omega M.empty L.carrier R.carrier f g d h Cross n l' r' costs ∧
      InternalEvalTreeCode M U G.carrier n q' N space parent depth paths lo hi new ∧
      NodeValueReadback M G N lo hi val (M.succ i) (G.inverse (M.app val node)) new ∧
      M.app new node = G.id ∧
      PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L.carrier R.carrier f g d h Cross
        (M.app p n) (M.app q n) rn rd := by
  let j := M.app lo node
  let a := M.app val node
  have jN := collapse_cut_below hn (tree.hiMap.2 _ tn).1 (tree.nonempty_nonroot node tn nonroot)
  have jω := M.omega_ord.1 _ hn _ jN
  obtain ⟨i,_,eq⟩ := (M.pred j jω).resolve_left notZero
  have jN' : M.mem (M.succ i) n := eq ▸ jN
  have aG := (tree.valueMap.2 _ tn).1
  have iaG := inverse_mem G aG
  have designated (t : M.obj) (hit : t = i ∨ t = M.succ i) :=
    same t (hit.elim (fun e => .inl (e.symm ▸ eq)) (fun e => .inr (e.trans eq.symm)))
  obtain ⟨l',r',p',q',LP,RP,newRows,newBudget⟩ := right_transfer_paired_budget lEmb lLit rEmb rLit
    lMetric rMetric (baseL _ iaG) (baseR _ iaG) hn jN' WL WR P S E rows designated tape bound last
  obtain ⟨new,NT,read⟩ := right_transfer_value_map G baseEmb baseLit iaG jN' tree S RP
  exact ⟨i,l',r',p',q',new,eq,LP,RP,newRows,NT,read,(read.left node tn eq).trans (G.inv_law _ aG).1,newBudget⟩

end IU16410.DouchaMixed

