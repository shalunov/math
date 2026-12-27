import DouchaSymProductSkip16410
import DouchaSymFactorScans16410

/-! A genuine model-finite symmetrization-admissible list on one node
of the signed tree. The selected right scan ends at the factor unit.
The selected left scan is the exact indexed product, not the product
of the full original node. No replacement or metric amalgam asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 57000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem literal_scan_in_ambient {F U : GroupCode M} {f w m p : M.obj}
    (I : LiteralInclusion F U f) (S : WordScan F w m p) (W : M.Map w m F.carrier) :
    WordScan U w m p := by
  have id : F.id = U.id := (I.read _ F.unit_mem).symm.trans I.embed.1.2.1
  refine ⟨⟨S.map.1,fun _ h => ⟨I.sub _ (S.map.2 _ h).1,(S.map.2 _ h).2⟩⟩,
    S.start.trans id,?_⟩
  intro i hi
  exact (S.step i hi).trans (I.mul (S.map.2 _ ((M.mem_succ _ _).mpr (.inl hi))).1 (W.2 _ hi).1)

theorem selected_right_is_node_value {B F U : GroupCode M}
    {f g n q N space parent depth paths lo hi val t r A m ranks r' q' : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (tn : M.mem t N)
    (slim : ∀ c, M.mem c N → M.app val c = B.id)
    (W : M.Map r n U.carrier) (S : WordScan U r n q)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (W' : M.Map r' m F.carrier) (S' : WordScan F r' m q')
    (read : ∀ j, M.mem j m → M.app r' j = M.app r (M.app ranks j)) :
    ∃ cursor, M.Map cursor (M.succ n) (M.succ m) ∧
      (∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cursor k)) ∧
      M.app q' m = M.app val t := by
  have fw := bank.rank.length
  obtain ⟨c,C,cr⟩ := count_cut_graph hn fw bank.rank.map (fun i j hi hj => (bank.order i j hi hj).mp)
  have bTop := (T.hiMap.2 _ tn).1
  have aTop := (T.loMap.2 _ tn).1
  have bnd := (eval_interval_ordinals hn T tn).2
  have loLe : CutLE M (M.app lo t) (M.app hi t) := by
    classical
    by_cases eq : t = M.empty
    · subst t
      rw [T.rootLo,T.rootHi]
      exact cut_le_from_not_lt M.laws.infinity.1.1 hn (M.laws.empty_spec _)
    · exact .inr (T.nonempty_nonroot _ tn eq)
  have top := selected_right_clean_readback IB hn T G tn slim W S (literal_scan_in_ambient IF S' W')
    bank read C cr (M.app hi t) bTop (cut_le_no_reverse bnd loLe) (.inl rfl)
    (clean_node_endpoints hn T G tn).2
  have atEnd := count_cut_at_end fw bank.rank.map (cr _ bTop) (fun i ia => ((bank.read i).mp ia).2.1.1.1)
  rw [atEnd] at top
  have firstU := (S.map.2 _ aTop).1
  have terminalU := IF.sub _ (S'.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have valU := IB.sub _ (T.valueMap.2 _ tn).1
  have eq := top.trans (T.product _ tn).symm
  have undo (z : M.obj) (zu : M.mem z U.carrier) :
      U.prod (U.inverse (M.app q (M.app lo t))) (U.prod (M.app q (M.app lo t)) z) = z := by
    calc
      _ = U.prod (U.prod (U.inverse (M.app q (M.app lo t))) (M.app q (M.app lo t))) z :=
        (U.assoc _ _ _ (inverse_mem U firstU) firstU zu).symm
      _ = U.prod U.id z := congrArg (fun a => U.prod a z) (U.inv_law _ firstU).1
      _ = z := (U.unit_law _ zu).1
  exact ⟨c,C,cr,(undo _ terminalU).symm.trans
    ((congrArg (U.prod (U.inverse (M.app q (M.app lo t)))) eq).trans (undo _ valU))⟩

structure SignedSymNodeScans (M : ZFCModel.{0}) (F : GroupCode M)
    (d Q n m ranks l r costs l' r' c p q totals : M.obj) : Prop where
  factor : SelectedFactorScans M F d Q m ranks l r costs l' r' c p q totals
  cutCursor : ∃ cursor, M.Map cursor (M.succ n) (M.succ m) ∧
    (∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cursor k))
  unit : M.app q m = F.id

/-- Exact increasing within-node list, with the genuine signed-overlap
proof and both indexed factor products, including the empty roster. -/
theorem signed_sym_node_scans {a b c h : M.obj}
    (B : SignedGroupChart M a) (L : SignedGroupChart M b)
    (R : SignedGroupChart M c) (U : SignedGroupChart M h)
    {f g k d e Q n flags costs N space parent depth paths lo hi x y l r p q val t : M.obj}
    (IB : LiteralInclusion B.group U.group f) (IL : LiteralInclusion L.group U.group g)
    (IR : LiteralInclusion R.group U.group k) (baseAlphabet : M.sub a h)
    (overlap : ∀ v, M.mem v b → M.mem v c → M.mem v a)
    (DL : MetricCuts L.group d) (DR : MetricCuts R.group e)
    (hn : M.mem n M.omega) (tn : M.mem t N)
    (Qprod : M.Product M.omega M.omega Q) (Costs : M.Map costs n Q)
    (D : SlimStepState M B.group L.group R.group U.group d e n flags costs N space parent depth paths lo hi
      x y l r p q val)
    (slim : ∀ t, M.mem t N → M.app val t = B.group.id)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) B.group.carrier → M.app r i = U.group.id) :
    ∃ A m ranks, SymRowRoster M U.group n N depth paths lo hi r t A m ranks ∧
      ((∃ l' r' c p' q' total, SignedSymNodeScans M L.group d Q n m ranks l r costs l' r' c p' q' total) ∨
       (∃ l' r' c p' q' total, SignedSymNodeScans M R.group e Q n m ranks l r costs l' r' c p' q' total)) := by
  have shared := signed_factor_overlap B L R U baseAlphabet IL.sub overlap
  obtain ⟨A,m,ranks,bank,side⟩ := symmetrization_factor_roster DL DR hn tn Qprod Costs D simple shared
  refine ⟨A,m,ranks,bank,?_⟩
  have baseI : B.group.id = U.group.id := (IB.read _ B.group.unit_mem).symm.trans IB.embed.1.2.1
  rcases side with ⟨l',r',cs,p',q',tot,S⟩|⟨l',r',cs,p',q',tot,S⟩
  · obtain ⟨cur,C,cr,valQ⟩ := selected_right_is_node_value IB IL hn D.tree D.balance.geometry tn
      slim D.rightWord D.rightScan bank S.rightMap S.rightScan S.rightRead
    have id : L.group.id = U.group.id := (IL.read _ L.group.unit_mem).symm.trans IL.embed.1.2.1
    exact .inl ⟨l',r',cs,p',q',tot,S,⟨cur,C,cr⟩,(valQ.trans (slim _ tn)).trans (baseI.trans id.symm)⟩
  · obtain ⟨cur,C,cr,valQ⟩ := selected_right_is_node_value IB IR hn D.tree D.balance.geometry tn
      slim D.rightWord D.rightScan bank S.rightMap S.rightScan S.rightRead
    have id : R.group.id = U.group.id := (IR.read _ R.group.unit_mem).symm.trans IR.embed.1.2.1
    exact .inr ⟨l',r',cs,p',q',tot,S,⟨cur,C,cr⟩,(valQ.trans (slim _ tn)).trans (baseI.trans id.symm)⟩

end IU16410.DouchaMixed
