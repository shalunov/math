import DouchaAmbientCrossOrder16410

/-! The actual ambient one-node replacement now has a full internal
ambient BudgetTape below any strictly larger original bound. The
geometry, global metric, and arbitrary mixed-word splice are separate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem cross_balance_equal_sums {a b c d s t : Radius M}
    (h : CommonMassBalance M (M.ordered a.num a.den) (M.ordered b.num b.den)
      (M.ordered c.num c.den) (M.ordered d.num d.den))
    (x : a.sum b s) (y : c.sum d t) : s.le t ∧ t.le s := by
  obtain ⟨D,A,B,C,E,P,Q,Dw,D0,fa,fb,fc,fe,am,bm,cm,em,pp,qq,eq⟩ := h
  have sm := token_mass_cost_add fa fb a.denNat b.denNat (tape_mass_radius_exact am) (tape_mass_radius_exact bm)
    pp (radius_sum_costSum a b s x)
  have tm := token_mass_cost_add fc fe c.denNat d.denNat (tape_mass_radius_exact cm) (tape_mass_radius_exact em)
    qq (radius_sum_costSum c d t y)
  exact ⟨token_mass_monotone Dw D0 sm tm (small_of_equinum eq),token_mass_monotone Dw D0 tm sm (sym_bound eq)⟩

theorem positive_terminal_radius {Q n costs totals : M.obj} {bound : Radius M}
    (nz : n ≠ M.empty) (T : BudgetTape M costs n Q totals)
    (B : Terminal M M.omega M.empty M.one n totals bound.num bound.den) :
    ∃ r : Radius M, M.app totals n = M.ordered r.num r.den ∧ r.le bound := by
  obtain ⟨_,a,b,c,eq,ht,h,le⟩ := B.resolve_left (fun z => nz z.1)
  let r : Radius M := ⟨a,b,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  exact ⟨r,(map_at T.graph ht).trans eq,(compare_iff r bound).mp le⟩

structure AmbientSpliceBudget (M : ZFCModel.{0})
    (Q n m cur oldCosts newCosts oldAmbient newAmbient oldSelected newSelected : M.obj)
    (bound : Radius M) : Prop where
  ambient : BudgetTape M newCosts n Q newAmbient
  terminal : Terminal M M.omega M.empty M.one n newAmbient bound.num bound.den
  balance : ∀ k, M.mem k (M.succ n) →
    CommonMassBalance M (M.app newAmbient k) (M.app oldSelected (M.app cur k))
      (M.app oldAmbient k) (M.app newSelected (M.app cur k))

/-- One actual selected pivot replacement at a strictly larger
*ambient* bound. Both global products and all nonselected rows and
costs are preserved by the earlier checked ordered correction. -/
theorem ambient_positive_splice_budget {B F U : GroupCode M}
    {f g d Q n m r q N space parent depth paths lo hi val t A ranks l p costs l' r' c p' q' oldTotals oldAmbient i k off cut subscan pivot : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F d) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N) (im : M.mem i m)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (slim : ∀ v, M.mem v N → M.app val v = B.id)
    (L : WordScan U l n p) (W : M.Map r n U.carrier) (R : WordScan U r n q)
    (C : M.Map costs n Q) (Old : BudgetTape M costs n Q oldAmbient)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p' q' oldTotals)
    (P : SingleFactorPivotBound M F d m l' p' oldTotals i k off cut subscan pivot) :
    ∃ old : Radius M, M.app oldAmbient n = M.ordered old.num old.den ∧
      ∀ bound : Radius M, old.le bound → ¬bound.le old →
        ∃ eps selectedBound : Radius M, ∃ new newScan activeCharge totals cur patched patchedScan correction charge newAmbient,
          AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' newScan
            patched patchedScan correction ∧
          AmbientSelectedCharges M F d n m A ranks cur Q l costs patched charge activeCharge totals selectedBound ∧
          AmbientSpliceBudget M Q n m cur costs charge oldAmbient newAmbient oldTotals totals bound ∧
          (∃ oldSelected : Radius M, M.app oldTotals m = M.ordered oldSelected.num oldSelected.den ∧
            oldSelected.sum eps selectedBound) ∧ WordScan U l n p ∧ M.app patchedScan n = M.app q n := by
  have hm := bank.rank.length
  have n0 := nonempty_set (((bank.read _).mp (bank.rank.map.2 _ im).1).1)
  have m0 := nonempty_set im
  obtain ⟨old,oldCode⟩ := positive_code_radius (budget_terminal_positive hn n0 Old)
  obtain ⟨sel,selCode,go⟩ := ambient_positive_selected_symmetrization IB IF Metric Qprod hn tN im
    T G slim L W R C bank S P
  refine ⟨old,oldCode,?_⟩
  intro bound le strict
  obtain ⟨eps,total,ambientSum,totalLe⟩ := radius_positive_slack bound old le strict
  obtain ⟨selectBound,selectedSum⟩ := radius_sum_exists sel eps
  obtain ⟨selLe,selLt⟩ := radius_sum_strict_left selectedSum
  obtain ⟨new,newScan,active,totals,cur,patched,patchedScan,correction,charge,PB,AP,AC,lS,endEq⟩ :=
    go selectBound selLe selLt
  obtain ⟨ambient,NA⟩ := budget_tape_exists hn Qprod AC.costMap (fun j jn => by
    classical
    by_cases h : M.mem j A
    · obtain ⟨r,eq,_,_,_⟩ := (AC.selected j jn h).2
      exact eq.symm ▸ positive_code r
    · rw [AC.untouched j jn h]
      exact (Old.next j jn).1)
  have full := ambient_budget_cross_balance hn hm bank.rank.map bank.rank.onto bank.order AP.cursorMap AP.count
    Old NA S.factor.budget AC.selectedTape S.factor.costRead (fun j jn jA => (AC.selected j jn jA).1) AC.untouched
  have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have curEnd := count_cut_at_end hm bank.rank.map (AP.count n nt) (fun j jA => ((bank.read j).mp jA).1)
  obtain ⟨newA,newCode⟩ := positive_code_radius (budget_terminal_positive hn n0 NA)
  obtain ⟨newS,newSel,newLe⟩ := positive_terminal_radius m0 AC.selectedTape AC.selectedTerminal
  have atEnd := full n nt
  rw [curEnd,newCode,selCode,oldCode,newSel] at atEnd
  have ambientLe := exact_radius_compare_trans (cross_balance_upper atEnd ambientSum selectedSum newLe) totalLe
  have final : Terminal M M.omega M.empty M.one n ambient bound.num bound.den :=
    .inr ⟨n0,newA.num,newA.den,_,rfl,newCode ▸ (NA.graph.2 _ nt).2,
      radius_valid newA,(compare_iff newA bound).mpr ambientLe⟩
  exact ⟨eps,selectBound,new,newScan,active,totals,cur,patched,patchedScan,correction,charge,ambient,
    AP,AC,⟨NA,final,full⟩,⟨sel,selCode,selectedSum⟩,lS,endEq⟩

end IU16410.DouchaMixed
