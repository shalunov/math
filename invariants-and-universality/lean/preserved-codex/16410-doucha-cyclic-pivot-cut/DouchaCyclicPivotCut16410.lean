import DouchaSymAdmissible16410

/-! A one-factor pivot comparison, without constructing a replacement
pair. The suffix scan is the actual shifted restriction after the
chosen row. Its metric cut uses the original positive selected total;
an unchanged equal row is a true diagonal, not Radius(0). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def cyclicPivot (F : GroupCode M) (front tail : M.obj) : M.obj :=
  F.prod (F.inverse front) (F.inverse tail)

theorem cyclic_pivot_mem {F : GroupCode M} {front tail : M.obj}
    (P : M.mem front F.carrier) (T : M.mem tail F.carrier) :
    M.mem (cyclicPivot F front tail) F.carrier :=
  product_mem F (inverse_mem F P) (inverse_mem F T)

theorem cyclic_pivot_cancels {F : GroupCode M} {front tail : M.obj}
    (P : M.mem front F.carrier) (T : M.mem tail F.carrier) :
    F.prod (F.prod front (cyclicPivot F front tail)) tail = F.id := by
  have ai := inverse_mem F P
  have ti := inverse_mem F T
  have eliminate : F.prod front (cyclicPivot F front tail) = F.inverse tail := by
    unfold cyclicPivot
    calc
      _ = F.prod (F.prod front (F.inverse front)) (F.inverse tail) := (F.assoc _ _ _ P ai ti).symm
      _ = F.prod F.id (F.inverse tail) := congrArg (fun z => F.prod z (F.inverse tail)) (F.inv_law _ P).2
      _ = F.inverse tail := (F.unit_law _ ti).1
  exact (congrArg (fun z => F.prod z tail) eliminate).trans (F.inv_law _ T).1

/-- The same positive cut on a pivot is the cut on the full product
versus identity, using two translations inside the one actual factor. -/
theorem cyclic_pivot_cut_iff {F : GroupCode M} {d front tail x : M.obj}
    (Metric : MetricCuts F d) (P : M.mem front F.carrier)
    (T : M.mem tail F.carrier) (X : M.mem x F.carrier) (q : Radius M) :
    q.small d x (cyclicPivot F front tail) ↔
      q.small d (F.prod (F.prod front x) tail) F.id := by
  have Y := cyclic_pivot_mem P T
  rw [← cyclic_pivot_cancels P T]
  exact (Metric.left _ _ _ P X Y q).trans
    (Metric.right _ _ _ T (product_mem F P X) (product_mem F P Y) q)

/-- A genuine suffix of the existing selected word together with the
exceptional value and exact pivot comparison. Zero-distance rows are
recorded by equality/diagonality, not a forged positive-radius code. -/
structure SingleFactorPivotBound (M : ZFCModel.{0}) (F : GroupCode M)
    (d m l' leftScan totals i suffixLen off cut subscan pivot : M.obj) : Prop where
  suffix : WordInterval M F.carrier l' (M.succ i) m suffixLen off cut
  suffixScan : WordScan F cut suffixLen subscan
  afterEquals : F.prod (M.app leftScan (M.succ i)) (M.app subscan suffixLen) = M.app leftScan m
  pivotRead : pivot = cyclicPivot F (M.app leftScan i) (M.app subscan suffixLen)
  pivotMem : M.mem pivot F.carrier
  pivotNeutral : F.prod (F.prod (M.app leftScan i) pivot) (M.app subscan suffixLen) = F.id
  sameCut : ∀ q : Radius M, q.small d (M.app l' i) pivot ↔ q.small d (M.app leftScan m) F.id
  exactBudget : ∃ r : Radius M, M.app totals m = M.ordered r.num r.den ∧ r.small d (M.app l' i) pivot
  upperBudget : ∀ r : Radius M, Terminal M M.omega M.empty M.one m totals r.num r.den →
    r.small d (M.app l' i) pivot
  unchangedDiagonals : ∀ j, M.mem j m → j ≠ i → ∀ r : Radius M, r.small d (M.app l' j) (M.app l' j)

theorem same_factor_selected_pivot_bound {F : GroupCode M}
    {d Q n m ranks l r costs l' r' c p q totals i : M.obj}
    (Metric : MetricCuts F d) (hm : M.mem m M.omega) (im : M.mem i m)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p q totals) :
    ∃ suffixLen off cut subscan pivot, SingleFactorPivotBound M F d m l' p totals i suffixLen off cut subscan pivot := by
  have iω := M.omega_ord.1 _ hm _ im
  have bound := collapse_succ_le hm im
  obtain ⟨k,off,cut,scan,W,scanW,after⟩ := word_interval_scan F hm (M.laws.infinity.1.2 _ iω) hm
    bound (.inl rfl) S.factor.leftMap S.factor.leftScan
  have ip := (M.mem_succ _ _).mpr (.inl im)
  have kp := (M.mem_succ _ _).mpr (.inr (rfl : k = k))
  have mp' : M.mem m (M.succ m) := (M.mem_succ _ _).mpr (.inr rfl)
  have leftP := (S.factor.leftScan.map.2 _ ip).1
  have tailP := (scanW.map.2 _ kp).1
  have row := (S.factor.leftMap.2 _ im).1
  let v := cyclicPivot F (M.app p i) (M.app scan k)
  have equiv (a : Radius M) : a.small d (M.app l' i) v ↔ a.small d (M.app p m) F.id := by
    have A := cyclic_pivot_cut_iff Metric leftP tailP row a
    rw [S.factor.leftScan.step _ im] at after
    rwa [after] at A
  have exact' : ∃ a : Radius M, M.app totals m = M.ordered a.num a.den ∧ a.small d (M.app l' i) v := by
    have data := S.factor.prefixCut m mp'
    rcases data with ⟨z,_,_⟩|⟨_,a,b,eq,valid,hit⟩
    · exact (M.laws.empty_spec _ (z ▸ im)).elim
    · let r := actual_radius valid
      have cut := (cut_test_iff r _ _ _).mp hit
      exact ⟨r,eq,(equiv r).mpr (S.unit ▸ cut)⟩
  have upper' (a : Radius M) (endBound : Terminal M M.omega M.empty M.one m totals a.num a.den) :
      a.small d (M.app l' i) v := by
    have h := factor_product_terminal_cut Metric hm S.factor.leftMap S.factor.rightMap
      S.factor.leftScan S.factor.rightScan S.factor.budget S.factor.rowCuts a endBound
    exact (equiv a).mpr (S.unit ▸ h)
  exact ⟨k,off,cut,scan,v,W,scanW,after,rfl,cyclic_pivot_mem leftP tailP,
    cyclic_pivot_cancels leftP tailP,equiv,exact',upper',
    fun j jm _ a => Metric.diag _ (S.factor.leftMap.2 _ jm).1 a⟩

end IU16410.DouchaMixed
