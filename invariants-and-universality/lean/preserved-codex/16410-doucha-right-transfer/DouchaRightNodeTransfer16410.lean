import DouchaRightPairedBudget16410

/-! Consume one selected nonroot node's actual value. Its right patch
changes its second-column product to the identity at no certified cost. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private theorem left_fixed (U : GroupCode M) {x y : M.obj}
    (xu : M.mem x U.carrier) (yu : M.mem y U.carrier) (eq : U.prod x y = x) : y = U.id := by
  have inv := inverse_mem U xu
  calc
    y = U.prod U.id y := (U.unit_law _ yu).1.symm
    _ = U.prod (U.prod (U.inverse x) x) y :=
      congrArg (fun s => U.prod s y) (U.inv_law _ xu).1.symm
    _ = U.prod (U.inverse x) (U.prod x y) := U.assoc _ _ _ inv xu yu
    _ = U.prod (U.inverse x) x := congrArg (U.prod (U.inverse x)) eq
    _ = U.id := (U.inv_law _ xu).1

/-- Read the selected boundary from the internal tree itself. The
conclusion retains the exact radius graph and exhibits a real word scan
of the altered original node interval whose product is the identity. -/
theorem right_transfer_tree_node {L R U : GroupCode M}
    {Q B f g d h Cross n l r p q costs sums top radiusNum radiusDen
      N space parent depth paths lo hi value node : M.obj}
    (tree : InternalEvalTreeCode M U B n q N space parent depth paths lo hi value)
    (tn : M.mem node N) (nonroot : node ≠ M.empty) (next : M.mem (M.app hi node) n)
    (loBase : M.sub B L.carrier) (roBase : M.sub B R.carrier)
    (lEmb : Embedding L U f) (lLit : ∀ x, M.mem x L.carrier → M.app f x = x)
    (rEmb : Embedding R U g) (rLit : ∀ x, M.mem x R.carrier → M.app g x = x)
    (lMetric : MetricCuts L d) (rMetric : MetricCuts R h)
    (hn : M.mem n M.omega)
    (WL : M.Map l n U.carrier) (WR : M.Map r n U.carrier)
    (P : WordScan U l n p) (S : WordScan U r n q) (E : M.Map costs n Q)
    (rows : AllRows M M.omega M.empty L.carrier R.carrier f g d h Cross n l r costs)
    (same : ∀ t, (M.app hi node = M.succ t ∨ t = M.app hi node) →
      SameFactorCut M L d (M.app l t) (M.app r t) (M.app costs t) ∨
      SameFactorCut M R h (M.app l t) (M.app r t) (M.app costs t))
    (tape : TapeCode M M.omega M.empty M.one Q n top costs sums)
    (bound : IsRadius M M.omega M.empty radiusNum radiusDen)
    (last : Terminal M M.omega M.empty M.one n sums radiusNum radiusDen) :
    ∃ i l' r' p' q' len off part read,
      M.app hi node = M.succ i ∧
      RightWordPatch M U n i (M.app value node) l p l' p' ∧
      RightWordPatch M U n i (M.app value node) r q r' q' ∧
      AllRows M M.omega M.empty L.carrier R.carrier f g d h Cross n l' r' costs ∧
      WordInterval M U.carrier r' (M.app lo node) (M.app hi node) len off part ∧
      WordScan U part len read ∧ M.app read len = U.id ∧
      PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L.carrier R.carrier f g d h Cross
        (M.app p n) (M.app q n) radiusNum radiusDen := by
  let a := M.app value node
  let b := M.app hi node
  let u := M.app lo node
  have ub : M.mem u b := tree.nonempty_nonroot node tn nonroot
  have inB : M.mem a B := (tree.valueMap.2 _ tn).1
  have aL := loBase _ inB
  have aR := roBase _ inB
  have aU := lLit _ aL ▸ (lEmb.1.1.2 _ aL).1
  have bw := M.omega_ord.1 _ hn _ next
  obtain ⟨i,_,bi⟩ := (M.pred b bw).resolve_left (nonempty_set ub)
  have jN : M.mem (M.succ i) n := bi ▸ next
  have designated (t : M.obj) (H : t = i ∨ t = M.succ i) :=
    same t (H.elim (fun e => .inl (e.symm ▸ bi)) (fun e => .inr (e.trans bi.symm)))
  obtain ⟨l',r',p',q',LP,RP,newRows,budget⟩ :=
    right_transfer_paired_budget lEmb lLit rEmb rLit lMetric rMetric aL aR hn jN WL WR
      P S E rows designated tape bound last
  have uTop := (tree.loMap.2 _ tn).1
  have une : u ≠ M.succ i := fun e => not_self M _ ((e.trans bi.symm) ▸ ub)
  have eqOld := tree.product node tn
  have xU := (S.map.2 _ uTop).1
  have close : M.app q' b = M.app q' u := by
    calc
      M.app q' b = U.prod (M.app q b) (U.inverse a) := bi.symm ▸ RP.cutHere
      _ = U.prod (U.prod (M.app q u) a) (U.inverse a) :=
        congrArg (fun y => U.prod y (U.inverse a)) eqOld.symm
      _ = U.prod (M.app q u) (U.prod a (U.inverse a)) := U.assoc _ _ _ xU aU (inverse_mem U aU)
      _ = U.prod (M.app q u) U.id := congrArg (U.prod (M.app q u)) (U.inv_law _ aU).2
      _ = M.app q u := (U.unit_law _ xU).2
      _ = M.app q' u := (RP.otherCut _ uTop une).symm
  have uw := M.omega_ord.1 _ bw _ ub
  obtain ⟨len,off,part,read,I,Scan,mult⟩ :=
    word_interval_scan U hn uw bw (.inr ub) (.inr next) RP.word RP.newScan
  have z := left_fixed U (RP.newScan.map.2 _ uTop).1
    (Scan.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1 (mult.trans close)
  exact ⟨i,l',r',p',q',len,off,part,read,bi,LP,RP,newRows,I,Scan,z,budget⟩

end IU16410.DouchaMixed

