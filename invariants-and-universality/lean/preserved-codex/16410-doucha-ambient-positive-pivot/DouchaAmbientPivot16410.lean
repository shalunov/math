import DouchaAmbientPivotMaps16410

/-! A one-node ambient replacement from the actual selected words and
the true clean-cut readback. The complete left tape is not modified. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure AmbientSelectedPivot (M : ZFCModel.{0}) (U : GroupCode M)
    (n m A ranks cursor lo hi r q new qOld qNew patched patchedScan correction : M.obj) : Prop where
  word : M.Map patched n U.carrier
  scan : WordScan U patched n patchedScan
  correctionMap : M.Map correction (M.succ n) U.carrier
  cursorMap : M.Map cursor (M.succ n) (M.succ m)
  count : ∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cursor k)
  chosen : ∀ k, M.mem k n → M.mem k A → M.mem (M.app cursor k) m ∧
    M.app ranks (M.app cursor k) = k ∧ M.app patched k = M.app new (M.app cursor k)
  chosenRank : ∀ j, M.mem j m → M.mem (M.app ranks j) n ∧
    M.app patched (M.app ranks j) = M.app new j
  unchosen : ∀ k, M.mem k n → ¬M.mem k A → M.app patched k = M.app r k
  correctionRead : ∀ k, M.mem k (M.succ n) → M.app correction k =
    U.prod (U.prod (M.app q lo) (M.app qNew (M.app cursor k)))
      (U.inverse (U.prod (M.app q lo) (M.app qOld (M.app cursor k))))
  scanRead : ∀ k, M.mem k (M.succ n) →
    M.app patchedScan k = U.prod (M.app correction k) (M.app q k)
  outside : ∀ k, M.mem k (M.succ n) → (¬M.mem lo k ∨ ¬M.mem k hi) →
    M.app patchedScan k = M.app q k
  endRead : M.app patchedScan n = M.app q n

theorem actual_ambient_selected_pivot {B F U : GroupCode M}
    {f g n q N space parent depth paths lo hi val t r A m ranks old new qOld qNew cur : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (slim : ∀ c, M.mem c N → M.app val c = B.id)
    (W : M.Map r n U.carrier) (S : WordScan U r n q)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (B0 : M.Map old m F.carrier) (D0 : M.Map new m F.carrier)
    (bscan : WordScan F old m qOld) (dscan : WordScan F new m qNew)
    (oldRead : ∀ j, M.mem j m → M.app old j = M.app r (M.app ranks j))
    (sameTerminal : M.app qNew m = M.app qOld m)
    (curMap : M.Map cur (M.succ n) (M.succ m))
    (readCur : ∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cur k)) :
    ∃ patched patchedScan correction, AmbientSelectedPivot M U n m A ranks cur (M.app lo t)
      (M.app hi t) r q new qOld qNew patched patchedScan correction := by
  let a := M.app lo t
  let b := M.app hi t
  let x := M.app q a
  have hm := bank.rank.length
  have aTop := (T.loMap.2 _ tN).1
  have bTop := (T.hiMap.2 _ tN).1
  have aw := (eval_interval_ordinals hn T tN).1
  have bw := (eval_interval_ordinals hn T tN).2
  have topw := M.laws.infinity.1.2 _ hn
  have xU := (S.map.2 _ aTop).1
  have natCut k kt := M.omega_ord.1 _ topw k kt
  have oldScan := literal_scan_in_ambient IF bscan B0
  have newScan := literal_scan_in_ambient IF dscan D0
  have lifting : M.Map new m U.carrier :=
    ⟨D0.1,fun j jm => ⟨IF.sub _ (D0.2 j jm).1,(D0.2 j jm).2⟩⟩
  have advance (k : M.obj) (kn : M.mem k n) :=
    count_cut_advance hm bank.rank.map bank.rank.onto bank.order
      (readCur k ((M.mem_succ _ _).mpr (.inl kn))) (readCur _ (budget_succ_in_prefix hn kn))
  obtain ⟨patched,P,chosen,unchosen⟩ := model_cursor_patch W lifting curMap
    (fun k kn h => ((advance k kn).1 h).1)
  obtain ⟨corr,q',CR,Q',cr,qr⟩ := model_prefix_correction curMap oldScan.map newScan.map S.map xU
  have readOld := selected_right_clean_readback IB hn T G tN slim W S oldScan bank oldRead curMap readCur
  let newCut (k : M.obj) := U.prod x (M.app qNew (M.app cur k))
  let oldCut (k : M.obj) := U.prod x (M.app qOld (M.app cur k))
  have newU k kt := product_mem U xU (newScan.map.2 _ (curMap.2 k kt).1).1
  have oldU k kt := product_mem U xU (oldScan.map.2 _ (curMap.2 k kt).1).1
  have actualRead (k : M.obj) (kt : M.mem k (M.succ n)) (ka : ¬M.mem k a)
      (kb : CutLE M k b) (cl : CleanEvalCut M N depth paths lo hi t k) :
      M.app q' k = newCut k := by
    have equal : oldCut k = M.app q k := readOld k kt ka kb cl
    have crk : M.app corr k = U.prod (newCut k) (U.inverse (oldCut k)) := cr k kt
    rw [qr k kt,crk,← equal]
    exact (U.assoc _ _ _ (newU k kt) (inverse_mem U (oldU k kt)) (oldU k kt)).trans
      ((congrArg (U.prod (newCut k)) (U.inv_law _ (oldU k kt)).1).trans (U.unit_law _ (newU k kt)).2)
  have outside (k : M.obj) (kt : M.mem k (M.succ n)) (out : ¬M.mem a k ∨ ¬M.mem k b) :
      M.app q' k = M.app q k := by
    have equal : newCut k = oldCut k := by
      change U.prod x (M.app qNew (M.app cur k)) = U.prod x (M.app qOld (M.app cur k))
      rcases out with early|late
      · have cur0 := count_cut_at_start hm bank.rank.map (readCur k kt) (fun j jA h => by
          have aj : CutLE M a j := cut_le_from_not_lt aw
            (M.omega_ord.1 _ hn _ ((bank.read j).mp jA).1) ((bank.read j).mp jA).2.1.1.2
          exact early (cut_le_lt (natCut k kt) aj h))
        rw [cur0,newScan.start,oldScan.start]
      · have curM := count_cut_at_end hm bank.rank.map (readCur k kt) (fun j jA => by
          have bk := cut_le_from_not_lt bw (natCut k kt) late
          exact cut_lt_le (natCut k kt) ((bank.read j).mp jA).2.1.1.1 bk)
        rw [curM,sameTerminal]
    have g0 : M.app corr k = U.id := by
      have crk : M.app corr k = U.prod (newCut k) (U.inverse (oldCut k)) := cr k kt
      rw [crk,equal]
      exact (U.inv_law _ (oldU k kt)).2
    rw [qr k kt,g0]
    exact (U.unit_law _ (S.map.2 k kt).1).1
  have begin := outside M.empty (collapse_zero_bound hn) (.inl (M.laws.empty_spec _))
  have finish := outside n ((M.mem_succ _ _).mpr (.inr rfl)) (.inr (fun bad =>
    ((M.mem_succ _ _).mp bTop).elim (fun bn => cut_not_reverse hn bn bad)
      (fun e => not_self M _ (e ▸ bad))))
  have exactScan : WordScan U patched n q' := by
    refine ⟨Q',begin.trans S.start,?_⟩
    intro k kn
    have kt := (M.mem_succ _ _).mpr (.inl kn)
    have st := budget_succ_in_prefix hn kn
    classical
    by_cases hit : M.mem k A
    · obtain ⟨km,idx,sv⟩ := (advance k kn).1 hit
      have rs := ((bank.read k).mp hit).2.1
      have kle : CutLE M (M.succ k) b := collapse_succ_le bw rs.1.1
      have ska : ¬M.mem (M.succ k) a := fun bad =>
        rs.1.2 (M.omega_ord.2.1 _ aw _ bad _ ((M.mem_succ _ _).mpr (.inr rfl)))
      rw [actualRead k kt rs.1.2 (.inr rs.1.1) (residue_row_is_clean hn T tN rs),
        actualRead _ st ska kle (residue_successor_clean hn T kn rs),chosen k kn hit]
      change U.prod x (M.app qNew (M.app cur (M.succ k))) =
        U.prod (U.prod x (M.app qNew (M.app cur k))) (M.app new (M.app cur k))
      rw [sv,newScan.step _ km]
      exact (U.assoc _ _ _ xU (newScan.map.2 _ (curMap.2 _ kt).1).1 (lifting.2 _ km).1).symm
    · have sv := (advance k kn).2 hit
      have eq : M.app corr (M.succ k) = M.app corr k := by rw [cr _ st,cr _ kt,sv]
      rw [qr _ st,qr _ kt,eq,unchosen k kn hit,S.step _ kn]
      exact (U.assoc _ _ _ (CR.2 _ kt).1 (S.map.2 _ kt).1 (W.2 _ kn).1).symm
  have rankRead (j : M.obj) (jm : M.mem j m) :
      M.mem (M.app ranks j) n ∧ M.app patched (M.app ranks j) = M.app new j := by
    have hA := (bank.rank.map.2 _ jm).1
    have kn := ((bank.read _).mp hA).1
    obtain ⟨ha,he,_⟩ := (advance _ kn).1 hA
    have equal : M.app cur (M.app ranks j) = j := by
      rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ ha) (M.omega_ord.1 _ hm _ jm) with eq|lt|gt
      · exact eq
      · exact (not_self M _ (he ▸ (bank.order _ _ ha jm).mp lt)).elim
      · exact (not_self M _ (he ▸ (bank.order _ _ jm ha).mp gt)).elim
    exact ⟨kn,(chosen _ kn hA).trans (congrArg (M.app new) equal)⟩
  exact ⟨patched,q',corr,P,exactScan,CR,curMap,readCur,fun k kn hit =>
    ⟨((advance k kn).1 hit).1,((advance k kn).1 hit).2.1,chosen k kn hit⟩,rankRead,
    unchosen,cr,qr,outside,finish⟩

end IU16410.DouchaMixed
