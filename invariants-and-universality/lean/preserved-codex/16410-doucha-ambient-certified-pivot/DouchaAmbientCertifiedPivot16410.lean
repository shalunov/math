import DouchaAmbientSpliceBudget16410

/-! A single selected pivot certificate is retained through the ambient
budget recombination. The rank, row, scan, charges and bound refer to
the same actual model objects; there is no second pivot selection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure CertifiedSpliceRows (M : ZFCModel.{0})
    (n A chosen l r costs patched charge pivot : M.obj) : Prop where
  chosenIn : M.mem chosen n
  chosenSelected : M.mem chosen A
  atPivot : M.app patched chosen = pivot
  otherSelected : ∀ j, M.mem j n → M.mem j A → j ≠ chosen → M.app patched j = M.app l j
  unselected : ∀ j, M.mem j n → ¬M.mem j A →
    M.app patched j = M.app r j ∧ M.app charge j = M.app costs j

theorem certified_splice_rows {U F : GroupCode M}
    {d Q n N depth paths lo hi t m A ranks cur r q new qs ns pat ps corr
      i l r' l' c ls costs oldS active totals charge pivot : M.obj}
    {oldSel selBound : Radius M}
    (im : M.mem i m) (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c ls qs oldS)
    (PB : PositivePivotBudget M F d m Q i l' ls pivot new ns active totals oldSel selBound)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qs ns pat ps corr)
    (C : AmbientSelectedCharges M F d n m A ranks cur Q l costs pat charge active totals selBound) :
    CertifiedSpliceRows M n A (M.app ranks i) l r costs pat charge pivot := by
  refine ⟨(P.chosenRank i im).1,(bank.rank.map.2 _ im).1,
    (P.chosenRank i im).2.trans PB.right.here,?_,?_⟩
  · intro j jn jA ne
    obtain ⟨jm,rank,read⟩ := P.chosen j jn jA
    have different : M.app cur j ≠ i := fun eq => ne (rank.symm.trans (congrArg (M.app ranks) eq))
    exact read.trans ((PB.right.other _ jm different).trans
      ((S.factor.leftRead _ jm).trans (congrArg (M.app l) rank)))
  · intro j jn miss
    exact ⟨P.unchosen j jn miss,C.untouched j jn miss⟩

/-- Recombine costs on the actual supplied output word, not on any
newly chosen replacement. Reuse the existing token cross-balance. -/
theorem budget_of_certified_splice {U F : GroupCode M}
    {d Q n N depth paths lo hi t m A ranks cur r q new qs ns pat ps corr
      l r' l' c ls costs oldS oldA active newS charge : M.obj}
    {old sel eps top selTop bound : Radius M}
    (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) {i : M.obj} (im : M.mem i m)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c ls qs oldS)
    (Old : BudgetTape M costs n Q oldA)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qs ns pat ps corr)
    (C : AmbientSelectedCharges M F d n m A ranks cur Q l costs pat charge active newS selTop)
    (oldCode : M.app oldA n = M.ordered old.num old.den)
    (selCode : M.app oldS m = M.ordered sel.num sel.den)
    (ambientSum : old.sum eps top) (selectedSum : sel.sum eps selTop)
    (topLe : top.le bound) :
    ∃ total, AmbientSpliceBudget M Q n m cur costs charge oldA total oldS newS bound := by
  have n0 := nonempty_set (((bank.read _).mp (bank.rank.map.2 _ im).1).1)
  obtain ⟨ambient,NA⟩ := budget_tape_exists hn Qprod C.costMap (fun j jn => by
    classical
    by_cases h : M.mem j A
    · obtain ⟨r,eq,_,_,_⟩ := (C.selected j jn h).2
      exact eq.symm ▸ positive_code r
    · rw [C.untouched j jn h]
      exact (Old.next j jn).1)
  have full := ambient_budget_cross_balance hn bank.rank.length bank.rank.map bank.rank.onto
    bank.order P.cursorMap P.count Old NA S.factor.budget C.selectedTape S.factor.costRead
    (fun j jn jA => (C.selected j jn jA).1) C.untouched
  have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have curEnd := count_cut_at_end bank.rank.length bank.rank.map (P.count n nt)
    (fun j jA => ((bank.read j).mp jA).1)
  obtain ⟨newA,newCode⟩ := positive_code_radius (budget_terminal_positive hn n0 NA)
  obtain ⟨newSel,newSelCode,newLe⟩ := positive_terminal_radius (nonempty_set im) C.selectedTape C.selectedTerminal
  have atEnd := full n nt
  rw [curEnd,newCode,selCode,oldCode,newSelCode] at atEnd
  have ambientLe := exact_radius_compare_trans (cross_balance_upper atEnd ambientSum selectedSum newLe) topLe
  exact ⟨ambient,NA,.inr ⟨n0,newA.num,newA.den,_,rfl,newCode ▸ (NA.graph.2 _ nt).2,
      radius_valid newA,(compare_iff newA bound).mpr ambientLe⟩,full⟩

/-- One certified selected pivot, its literal rank and ambient readback,
and the recombined bound for those very witnesses. -/
theorem ambient_certified_positive_splice {B F U : GroupCode M}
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
    ∃ old sel : Radius M,
      M.app oldAmbient n = M.ordered old.num old.den ∧ M.app oldTotals m = M.ordered sel.num sel.den ∧
      ∀ bound : Radius M, old.le bound → ¬bound.le old →
        ∃ eps top selTop : Radius M, ∃ new newScan active totals cur patched patchedScan correction charge ambient,
          PositivePivotBudget M F d m Q i l' p' pivot new newScan active totals sel selTop ∧
          AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' newScan
            patched patchedScan correction ∧
          AmbientSelectedCharges M F d n m A ranks cur Q l costs patched charge active totals selTop ∧
          CertifiedSpliceRows M n A (M.app ranks i) l r costs patched charge pivot ∧
          AmbientSpliceBudget M Q n m cur costs charge oldAmbient ambient oldTotals totals bound ∧
          old.sum eps top ∧ sel.sum eps selTop ∧ top.le bound ∧
          WordScan U l n p ∧ M.app patchedScan n = M.app q n := by
  have n0 := nonempty_set (((bank.read _).mp (bank.rank.map.2 _ im).1).1)
  obtain ⟨old,oldCode⟩ := positive_code_radius (budget_terminal_positive hn n0 Old)
  obtain ⟨sel,selCode,go⟩ := ambient_positive_selected_symmetrization IB IF Metric Qprod hn tN im
    T G slim L W R C bank S P
  refine ⟨old,sel,oldCode,selCode,?_⟩
  intro bound le strict
  obtain ⟨eps,top,ambientSum,topLe⟩ := radius_positive_slack bound old le strict
  obtain ⟨selTop,selectedSum⟩ := radius_sum_exists sel eps
  obtain ⟨selLe,selLt⟩ := radius_sum_strict_left selectedSum
  obtain ⟨new,newScan,active,totals,cur,patched,patchedScan,correction,charge,PB,AP,AC,lS,endEq⟩ :=
    go selTop selLe selLt
  obtain ⟨ambient,BT⟩ := budget_of_certified_splice Qprod hn im bank S Old AP AC
    oldCode selCode ambientSum selectedSum topLe
  exact ⟨eps,top,selTop,new,newScan,active,totals,cur,patched,patchedScan,correction,charge,ambient,
    PB,AP,AC,certified_splice_rows im bank S PB AP AC,BT,ambientSum,selectedSum,topLe,lS,endEq⟩

end IU16410.DouchaMixed
