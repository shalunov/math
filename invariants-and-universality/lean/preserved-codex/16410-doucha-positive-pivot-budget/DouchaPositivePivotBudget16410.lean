import DouchaUniformPivotSlack16410

/-! Actual selected-node symmetrization at a strictly larger internal
rational budget, with genuine positive epsilon/m shares on diagonals.
The original left selected word and both terminal products are retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 53000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure PositivePivotBudget (M : ZFCModel.{0}) (F : GroupCode M)
    (d m Q i l' p pivot new scan charge totals : M.obj) (old bound : Radius M) : Prop where
  right : SelectedPivotReplacement M F m l' p i pivot new scan
  chargeMap : M.Map charge m Q
  tape : BudgetTape M charge m Q totals
  cuts : ∀ j, M.mem j m → SameFactorCut M F d (M.app l' j) (M.app new j) (M.app charge j)
  terminal : Terminal M M.omega M.empty M.one m totals bound.num bound.den
  positiveAllocation : ∃ (eps summed share : Radius M) (denom T own : M.obj),
    UniformPivotSlack M old eps summed share m i denom T own ∧ summed.le bound ∧
    ∀ j, M.mem j m → ∃ (A : M.obj) (r : Radius M),
      TokenFiber M T own j A ∧ TokenMass M A denom r.num r.den ∧
      M.app charge j = M.ordered r.num r.den ∧
      (j = i → old.le r) ∧ (j ≠ i → r.le share ∧ share.le r)

/-- No two-sided amalgam norm is used. Each nominal quantity and row
code remains in the exact same membership model and chosen factor. -/
theorem positive_budget_selected_symmetrization {F : GroupCode M}
    {d Q n m ranks l r costs l' r' c p q oldTotals i k off cut subscan pivot : M.obj}
    (Metric : MetricCuts F d) (Qprod : M.Product M.omega M.omega Q)
    (hm : M.mem m M.omega) (im : M.mem i m)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p q oldTotals)
    (P : SingleFactorPivotBound M F d m l' p oldTotals i k off cut subscan pivot) :
    ∃ old : Radius M, M.app oldTotals m = M.ordered old.num old.den ∧
      ∀ bound : Radius M, old.le bound → ¬bound.le old →
        ∃ new scan charge totals, PositivePivotBudget M F d m Q i l' p pivot new scan charge totals old bound ∧
          M.app scan m = M.app q m := by
  obtain ⟨old,oldCode,oldCut⟩ := P.exactBudget
  refine ⟨old,oldCode,?_⟩
  intro bound le lt
  obtain ⟨eps,summed,eq,sumBound⟩ := radius_positive_slack bound old le lt
  obtain ⟨share,denom,T,own,Alloc⟩ := uniform_pivot_slack hm im eq
  obtain ⟨charge,totals,C,BT,rows,masses⟩ := genuine_token_budget hm Alloc.denomNat Alloc.denomPos
    Qprod Alloc.finite Alloc.owner Alloc.onto
  obtain ⟨new,scan,N⟩ := selected_pivot_replacement hm im S.factor.leftMap S.factor.leftScan P
  have rowData (j : M.obj) (jm : M.mem j m) :
      ∃ (A : M.obj) (r : Radius M), TokenFiber M T own j A ∧ TokenMass M A denom r.num r.den ∧
        M.app charge j = M.ordered r.num r.den ∧
        (j = i → old.le r) ∧ (j ≠ i → r.le share ∧ share.le r) := by
    obtain ⟨A,r,fibre,den,card,eq⟩ := rows _ jm
    have mass : TokenMass M A denom r.num r.den := by
      rw [den]
      exact token_mass_exact_denom card
    exact ⟨A,r,fibre,mass,eq,fun e => Alloc.pivotDominates _ _ (e ▸ fibre) mass,
      fun ne => Alloc.equalShare _ _ _ jm ne fibre mass⟩
  have terminal : Terminal M M.omega M.empty M.one m totals bound.num bound.den := by
    have mt : M.mem m (M.succ m) := (M.mem_succ _ _).mpr (.inr rfl)
    have whole : TokenBefore M T own m T := fun x =>
      ⟨fun hx => ⟨hx,_,(Alloc.owner.2 _ hx).2,(Alloc.owner.2 _ hx).1⟩,And.left⟩
    obtain ⟨a,b,raw,mass⟩ := masses _ mt _ whole
    have nz : m ≠ M.empty := nonempty_set im
    obtain ⟨q,eq⟩ := positive_code_radius (budget_terminal_positive hm nz BT)
    obtain ⟨aEq,bEq⟩ := ordered_inj (raw.symm.trans eq)
    have qMass : TokenMass M T denom q.num q.den := by rw [← aEq,← bEq]; exact mass
    have qsum := token_mass_monotone Alloc.denomNat Alloc.denomPos qMass Alloc.total (M.refl_bound _)
    have qbound := exact_radius_compare_trans qsum sumBound
    exact .inr ⟨nz,q.num,q.den,_,rfl,eq ▸ (BT.graph.2 _ mt).2,radius_valid q,
      (compare_iff q bound).mpr qbound⟩
  refine ⟨new,scan,charge,totals,⟨N,C,BT,?_,terminal,⟨eps,summed,share,denom,T,own,Alloc,sumBound,rowData⟩⟩,N.unit.trans S.unit.symm⟩
  intro j jm
  obtain ⟨A,a,_,_,code,ifPivot,_⟩ := rowData _ jm
  have lF := (S.factor.leftMap.2 _ jm).1
  have rF := (N.word.2 _ jm).1
  refine ⟨a,code,lF,rF,?_⟩
  classical
  by_cases hit : j = i
  · subst j
    rw [N.here]
    exact Metric.upper _ _ lF P.pivotMem old a (ifPivot rfl) oldCut
  · rw [N.other _ jm hit]
    exact P.unchangedDiagonals _ jm hit a

end IU16410.DouchaMixed
