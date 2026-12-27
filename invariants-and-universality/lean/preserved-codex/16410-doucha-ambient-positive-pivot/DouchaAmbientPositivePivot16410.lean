import DouchaAmbientPivot16410

/-! Bind the actual positive selected-factor slack to the lifted
ambient rows with a genuine cost map, retaining all other cost slots.
This does not claim an ambient total-cost inequality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 71000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure AmbientSelectedCharges (M : ZFCModel.{0}) (F : GroupCode M)
    (d n m A ranks cur Q l oldCosts patched charge activeCharge totals : M.obj) (bound : Radius M) : Prop where
  costMap : M.Map charge n Q
  selectedTape : BudgetTape M activeCharge m Q totals
  selectedTerminal : Terminal M M.omega M.empty M.one m totals bound.num bound.den
  selected : ∀ k, M.mem k n → M.mem k A →
    M.app charge k = M.app activeCharge (M.app cur k) ∧
    SameFactorCut M F d (M.app l k) (M.app patched k) (M.app charge k)
  selectRank : ∀ j, M.mem j m → M.app charge (M.app ranks j) = M.app activeCharge j
  untouched : ∀ k, M.mem k n → ¬M.mem k A → M.app charge k = M.app oldCosts k

/-- Correct a single actual node at strictly larger selected rational
budget, without changing either whole product. The budget asserted
is exactly the selected tape, not the combined ambient cost. -/
theorem ambient_positive_selected_symmetrization {B F U : GroupCode M}
    {f g d Q n m r q N space parent depth paths lo hi val t A ranks l p costs l' r' c p' q' oldTotals i k off cut subscan pivot : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F d) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N) (im : M.mem i m)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (slim : ∀ v, M.mem v N → M.app val v = B.id)
    (L : WordScan U l n p) (W : M.Map r n U.carrier) (R : WordScan U r n q)
    (C : M.Map costs n Q)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p' q' oldTotals)
    (P : SingleFactorPivotBound M F d m l' p' oldTotals i k off cut subscan pivot) :
    ∃ old : Radius M, M.app oldTotals m = M.ordered old.num old.den ∧
      ∀ bound : Radius M, old.le bound → ¬bound.le old →
        ∃ new newScan activeCharge totals cur patched patchedScan correction charge,
          PositivePivotBudget M F d m Q i l' p' pivot new newScan activeCharge totals old bound ∧
          AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new q' newScan
            patched patchedScan correction ∧
          AmbientSelectedCharges M F d n m A ranks cur Q l costs patched charge activeCharge totals bound ∧
          WordScan U l n p ∧ M.app patchedScan n = M.app q n := by
  obtain ⟨old,oldRead,go⟩ := positive_budget_selected_symmetrization Metric Qprod bank.rank.length im S P
  refine ⟨old,oldRead,?_⟩
  intro bound le strict
  obtain ⟨new,newScan,active,totals,PB,endEq⟩ := go bound le strict
  obtain ⟨cur,curMap,cr⟩ := S.cutCursor
  obtain ⟨patched,patchedScan,correction,E⟩ := actual_ambient_selected_pivot IB IF hn tN T G slim W R bank
    S.factor.rightMap PB.right.word S.factor.rightScan PB.right.scan S.factor.rightRead endEq curMap cr
  obtain ⟨charge,CM,activeRead,untouched⟩ := model_cursor_patch C PB.chargeMap curMap
    (fun j jn h => (E.chosen j jn h).1)
  have selected (j : M.obj) (jn : M.mem j n) (ja : M.mem j A) :
      M.app charge j = M.app active (M.app cur j) ∧
      SameFactorCut M F d (M.app l j) (M.app patched j) (M.app charge j) := by
    obtain ⟨mem,rank,row⟩ := E.chosen j jn ja
    refine ⟨activeRead j jn ja,?_⟩
    have h := PB.cuts _ mem
    rw [S.factor.leftRead _ mem,rank,← row,← activeRead j jn ja] at h
    exact h
  have rankRead (j : M.obj) (jm : M.mem j m) : M.app charge (M.app ranks j) = M.app active j := by
    have hit := (bank.rank.map.2 _ jm).1
    have jn := ((bank.read _).mp hit).1
    have h := E.chosen _ jn hit
    have idx : M.app cur (M.app ranks j) = j := by
      have hm := bank.rank.length
      rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ h.1) (M.omega_ord.1 _ hm _ jm) with eq|lt|gt
      · exact eq
      · exact (not_self M _ (h.2.1 ▸ (bank.order _ _ h.1 jm).mp lt)).elim
      · exact (not_self M _ (h.2.1 ▸ (bank.order _ _ jm h.1).mp gt)).elim
    exact (activeRead _ jn hit).trans (congrArg (M.app active) idx)
  exact ⟨new,newScan,active,totals,cur,patched,patchedScan,correction,charge,PB,E,
    ⟨CM,PB.tape,PB.terminal,selected,rankRead,untouched⟩,L,E.endRead⟩

end IU16410.DouchaMixed
