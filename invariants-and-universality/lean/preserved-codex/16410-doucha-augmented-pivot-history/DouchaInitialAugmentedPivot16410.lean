import DouchaAugmentedPivotSerial16410

/-! The actual stage-zero state uses the original right tape and
scans, the empty processed relation, and the literal reserve slot 0. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 108000000
set_option maxRecDepth 25200

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem empty_processed_pivot_marks (M : ZFCModel.{0})
    (seed l r id z n N depth paths lo hi : M.obj) :
    M.Map M.empty M.empty (M.succ n) ∧
      ProcessedPivotMarks M seed l r id z n N depth paths lo hi M.empty M.empty := by
  have no (i : M.obj) (h : M.mem i M.empty) : False := M.laws.empty_spec i h
  exact ⟨⟨fun i h => (no i h).elim,fun i h => (no i h).elim⟩,
    ⟨⟨fun i h => (no i h).elim,fun i _ h _ => (no i h).elim⟩,fun i h => (no i h).elim⟩⟩

theorem budget_terminal_at_own_radius {n Q costs totals : M.obj} {r : Radius M}
    (n0 : n ≠ M.empty) (T : BudgetTape M costs n Q totals)
    (code : M.app totals n = M.ordered r.num r.den) :
    Terminal M M.omega M.empty M.one n totals r.num r.den := by
  have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨P,prod⟩ := M.cartesian r.num r.den
  exact .inr ⟨n0,r.num,r.den,_,rfl,code ▸ (T.graph.2 _ nt).2,
    radius_valid r,(compare_iff r r).mpr ⟨P,P,prod,prod,M.refl_bound P⟩⟩

theorem augmented_pivot_initial {B L R U : GroupCode M}
    {d e Q n N space parent depth paths lo hi val x y l r p q costs totals caps
      CoreBox CoreGood Box Good : M.obj}
    {initial ceiling : Radius M}
    (hn : M.mem n M.omega) (base : M.sub B.carrier U.carrier)
    (Core : PivotGoodGraph M B L R U d e n Q N space parent depth paths lo hi val x y l p CoreBox CoreGood)
    (G : AugmentedPivotGoodGraph M CoreBox CoreGood r l U.id n N depth paths lo hi caps Box Good)
    (start : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals)
    (simple : ∀ j, M.mem j n → M.mem (M.app r j) B.carrier → M.app r j = U.id)
    (R : ProgressiveReserve M Q N caps initial ceiling)
    (old : Terminal M M.omega M.empty M.one n totals initial.num initial.den) :
    M.mem (PackAugmentedPivot M r q costs totals M.empty) Box ∧
      M.atPair Good M.empty (PackAugmentedPivot M r q costs totals M.empty) := by
  have Nw := start.tree.parentCode.nodeCount
  have zero := collapse_zero_bound Nw
  apply G.publish_pack Nw zero (Core.box.covers start.rightWord start.rightScan.map start.costMap start.budget.graph)
    (Core.initial hn base start simple)
    (empty_processed_pivot_marks M r l r U.id M.empty n N depth paths lo hi).2
  · exact (raw_future_pivot_seed_iff hn start.tree start.rightWord start.rightWord).mpr
      (fun _ _ _ _ _ => rfl)
  · exact raw_at_pivot_cap_of_terminal R.map zero R.zero old

end IU16410.DouchaMixed
