import DouchaSymCutRanks16410
import DouchaSymCleanCuts16410

/-! Read back the right-hand product at every clean original cut.
A skipped immediate child has unchanged original endpoints by its
actual slim value; skipped residual letters are literally identity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawCleanAgreement (M : ZFCModel.{0})
    (z top N depth paths lo hi node a b counts rightScan selectedScan mul initial k : M.obj) : Prop :=
  M.mem k top → ¬M.mem k a → (k = b ∨ M.mem k b) → RawCleanEvalCut M z N depth paths lo hi node k →
    ∀ u x y, M.atPair counts k u → M.atPair selectedScan u x → M.atPair rightScan k y →
      MulValues M mul initial x y

theorem dRawCleanAgreement (M : ZFCModel.{0})
    (z top N depth paths lo hi node a b counts rightScan selectedScan mul initial k : Nat) :
    M.D (fun e => RawCleanAgreement M (e z) (e top) (e N) (e depth) (e paths) (e lo) (e hi)
      (e node) (e a) (e b) (e counts) (e rightScan) (e selectedScan) (e mul) (e initial) (e k)) := by
  unfold RawCleanAgreement
  apply D.imp (D.atom M k top)
  apply D.imp (D.atom M k a).neg
  apply D.imp ((D.equal M k b).either (D.atom M k b))
  apply D.imp (dRawCleanEvalCut M z N depth paths lo hi node k)
  iterate 3 apply D.every
  exact (D.atPair M (counts+3) (k+3) 2).imp ((D.atPair M (selectedScan+3) 2 1).imp
    ((D.atPair M (rightScan+3) (k+3) 0).imp (dMulValues M (mul+3) (initial+3) 1 0)))

theorem selected_right_clean_readback {B U : GroupCode M}
    {f n q N space parent depth paths lo hi val t r A m ranks r' q' cursor : M.obj}
    (IB : LiteralInclusion B U f)
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B.carrier n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (nodeIn : M.mem t N)
    (allSlim : ∀ c, M.mem c N → M.app val c = B.id)
    (W : M.Map r n U.carrier) (S : WordScan U r n q) (R : WordScan U r' m q')
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (selectRead : ∀ j, M.mem j m → M.app r' j = M.app r (M.app ranks j))
    (cur : M.Map cursor (M.succ n) (M.succ m))
    (readCur : ∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cursor k)) :
    ∀ k, M.mem k (M.succ n) → ¬M.mem k (M.app lo t) → CutLE M k (M.app hi t) →
      CleanEvalCut M N depth paths lo hi t k →
      U.prod (M.app q (M.app lo t)) (M.app q' (M.app cursor k)) = M.app q k := by
  classical
  let a := M.app lo t
  let b := M.app hi t
  let ini := M.app q a
  have aTop : M.mem a (M.succ n) := (T.loMap.2 _ nodeIn).1
  have aw := (eval_interval_ordinals hn T nodeIn).1
  have bw := (eval_interval_ordinals hn T nodeIn).2
  have tops := M.laws.infinity.1.2 _ hn
  have iniU := (S.map.2 _ aTop).1
  have idEq : B.id = U.id := (IB.read _ B.unit_mem).symm.trans IB.embed.1.2.1
  let Rw (k : M.obj) := RawCleanAgreement M M.empty (M.succ n) N depth paths lo hi t a b cursor q q' U.mul ini k
  let Sem k := M.mem k (M.succ n) → ¬M.mem k a → CutLE M k b → CleanEvalCut M N depth paths lo hi t k →
    U.prod ini (M.app q' (M.app cursor k)) = M.app q k
  have unpack (k : M.obj) : Rw k ↔ Sem k := by
    constructor
    · intro H kt ka kb clean
      have cM := (cur.2 _ kt).1
      exact (mul_values_iff U iniU (R.map.2 _ cM).1).mp
        (H kt ka kb ((raw_clean_eval_cut_iff T nodeIn).mpr clean) _ _ _
          (cur.2 _ kt).2 (R.map.2 _ cM).2 (S.map.2 _ kt).2)
    · intro H kt ka kb clean u x y cu ux ky
      have cM := (cur.2 _ kt).1
      have A := (mul_values_iff U iniU (R.map.2 _ cM).1).mpr
        (H kt ka kb ((raw_clean_eval_cut_iff T nodeIn).mp clean))
      exact (map_at S.map ky) ▸ ((map_at cur cu).symm ▸ (map_at R.map ux)) ▸ A
  let env := push M.empty (push (M.succ n) (push N (push depth (push paths (push lo (push hi
    (push t (push a (push b (push cursor (push q (push q' (push U.mul (M.env ini))))))))))))))
  have proof : ∀ k, M.mem k M.omega → Rw k := by
    refine model_omega_strong M env (fun e => RawCleanAgreement M (e 1) (e 2) (e 3) (e 4) (e 5)
      (e 6) (e 7) (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) (e 0))
      (dRawCleanAgreement M 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0) ?_
    intro k kw ih
    apply (unpack k).mpr
    intro kT kA kB clean
    by_cases base : k = a
    · have ca : M.app cursor a = M.empty := count_cut_at_start bank.rank.length bank.rank.map
        (readCur _ aTop) (fun i iA => ((bank.read i).mp iA).2.1.1.2)
      rw [base,ca,R.start]
      exact (U.unit_law _ iniU).2
    · have ak : M.mem a k := (cut_le_from_not_lt aw kw kA).resolve_left (fun e => base e.symm)
      obtain ⟨i,iw,eq⟩ := (M.pred k kw).resolve_left (nonempty_set ak)
      have ik : M.mem i k := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
      have it : M.mem i (M.succ n) := M.omega_ord.2.1 _ tops _ kT _ ik
      have ib : M.mem i b := cut_lt_le bw ik kB
      have ia : ¬M.mem i a := by
        rcases (M.mem_succ _ _).mp (eq ▸ ak) with lt|es
        · exact cut_not_reverse iw lt
        · exact fun w => not_self M _ (es ▸ w)
      have iInside : InNode M lo hi t i := ⟨ib,ia⟩
      rcases residue_or_immediate_child hn T G nodeIn iInside with res|⟨c,cN,hc,ci⟩
      · have iN := collapse_cut_below hn (T.hiMap.2 _ nodeIn).1 ib
        have prev := (unpack i).mp (ih i ik) it ia (.inr ib) (residue_row_is_clean hn T nodeIn res)
        have adv := count_cut_advance bank.rank.length bank.rank.map bank.rank.onto bank.order
          (readCur i it) (eq ▸ readCur k kT)
        by_cases chosen : M.mem i A
        · obtain ⟨idx,atIdx,advance⟩ := adv.1 chosen
          have hop : M.app cursor k = M.succ (M.app cursor i) :=
            (congrArg (M.app cursor) eq).trans advance
          have selectedRow := (selectRead _ idx).trans (congrArg (M.app r) atIdx)
          have beforeU := (R.map.2 _ (cur.2 _ it).1).1
          have rowRead := (W.2 _ iN).1
          rw [hop,R.step _ idx,selectedRow]
          exact (U.assoc _ _ _ iniU beforeU rowRead).symm.trans
            ((congrArg (fun z => U.prod z (M.app r i)) prev).trans ((congrArg (M.app q) eq).trans (S.step _ iN)).symm)
        · have no : M.app r i = U.id := Classical.byContradiction fun bad =>
            chosen ((bank.read i).mpr ⟨iN,res,bad⟩)
          have hop : M.app cursor k = M.app cursor i :=
            (congrArg (M.app cursor) eq).trans (adv.2 chosen)
          rw [hop,prev,eq,S.step i iN,no]
          exact (U.unit_law _ (S.map.2 _ it).1).2.symm
      · have hcW := (eval_interval_ordinals hn T cN).2
        have loC := (eval_interval_ordinals hn T cN).1
        have itoc : CutLE M (M.app lo c) i := cut_le_from_not_lt loC iw ci.2
        have locK : M.mem (M.app lo c) k := cut_le_lt kw itoc ik
        have kHi : k = M.app hi c := by
          rcases collapse_succ_le hcW ci.1 with qe|bad
          · exact eq.trans qe
          · exact (clean _ cN hc ⟨locK,eq.symm ▸ bad⟩).elim
        have pair := immediate_child_cuts hn T G nodeIn cN hc
        have locT := (T.loMap.2 _ cN).1
        have locb := cut_le_le bw (.inr locK) kB
        have oldAgree := (unpack _).mp (ih _ locK) locT (cut_le_no_reverse loC pair.1)
          locb (child_start_is_clean hn T G cN hc)
        have sameCount := no_selected_in_cut bank.rank.length kw bank.rank.map (.inr locK)
          (readCur _ locT) (readCur _ kT) (fun s sk no sa => by
            have rs := ((bank.read s).mp sa).2.1
            exact rs.2 c cN hc.1 ⟨kHi ▸ sk,no⟩)
        have neutral := T.product c cN
        rw [allSlim _ cN,idEq] at neutral
        change U.prod ini (M.app q' (M.app cursor (M.app lo c))) = M.app q (M.app lo c) at oldAgree
        rw [← sameCount,oldAgree,kHi]
        exact (U.unit_law _ (S.map.2 _ locT).1).2.symm.trans neutral
  intro k kt
  exact (unpack k).mp (proof k (M.omega_ord.1 _ tops _ kt)) kt

end IU16410.DouchaMixed
