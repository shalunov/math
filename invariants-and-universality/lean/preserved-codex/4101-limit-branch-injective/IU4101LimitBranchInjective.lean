import IU4101LimitFreeBranch

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitAlphabet IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords
open IU4101RawPayload IU4101LimitLocation IU4101OrderedNumericWords IU4101ParentedChildren IU4101SuccessorRecords
open IU4101LimitMessages IU4101LimitFreeBranch IU4102.Native Classical
noncomputable section
namespace IU4101LimitBranchInjective
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 78000000
set_option maxRecDepth 18000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem message_length_eq (P : RawPlan M) (L W B C E D : M.obj) (r i t k : N M) (w w' : M.obj) :
    lo (messageNum P L W B C E D r i t k w) = lo (messageNum P L W B C E D r i t k w') := by
  let F (k : N M) := lo (messageNum P L W B C E D r i t k w) = lo (messageNum P L W B C E D r i t k w')
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let k := Num.norm (V.root M)
    exact (message_num_code P L W B C E (V.const D) (V.const w)
      (Num.const r) (Num.const i) (Num.const t) k).lo.eq
        (message_num_code P L W B C E (V.const D) (V.const w')
      (Num.const r) (Num.const i) (Num.const t) k).lo
  apply IU823FO.D.ind (r:=F) code _ _ k
  · unfold F
    rw [message_zero,message_zero]
  · intro j eq
    unfold F
    have len (u : M.obj) : lo (letterBlock P L W B C E D r i t u j) = t := lo_tab _ _
    rw [message_succ,message_succ,append_length,append_length,len,len,eq]

theorem succ_le {j n : N M} (h : j < n) : S j ≤ n := by
  rcases casesN n with z|⟨m,e⟩
  · exact (lt0 _ (z ▸ h)).elim
  · rw [e] at h ⊢
    rcases ltS.mp h with h|h
    · exact .inl (congrArg S h)
    · exact le_of_lt (succ_lt_succ h)

theorem message_position (P : RawPlan M) (L W B C E D : M.obj) (r i t n : N M) (w : M.obj)
    {k j : N M} (hk : k < n) (hj : j < t) :
    plus (lo (messageNum P L W B C E D r i t k w)) j < lo (messageNum P L W B C E D r i t n w) := by
  have len : lo (letterBlock P L W B C E D r i t w k) = t := lo_tab _ _
  have hb : plus (lo (messageNum P L W B C E D r i t k w)) j <
      lo (messageNum P L W B C E D r i t (S k) w) := by
    rw [message_succ,append_length,len]
    exact plus_strict_right _ hj
  exact tll hb (message_initial P L W B C E D r i t w (succ_le hk)).1

theorem at_main_word_equal {P : RawPlan M} {L W B C E D old old' w w' : M.obj}
    {r k m n j : N M} (hj : k ≤ j)
    (ep : extendLine P L W B C E D r k m n old w = extendLine P L W B C E D r k m n old' w') :
    mainWord P L W B C E D r j j n w = mainWord P L W B C E D r j j n w' := by
  have a := (extend_line_spec P L W B C E D r k m n old w).2 j
  have b := (extend_line_spec P L W B C E D r k m n old' w').2 j
  have c := a.symm.trans ((congrArg (fun p => read M p j.v) ep).trans b)
  have no : ¬ j < k := fun t => (hj.elim (fun e => (ne_of_lt t) e.symm)
    (fun z => ne_of_lt (IU823FO.trans z t) rfl))
  have e : freshRecord P L W B C E D r k m n w j = freshRecord P L W B C E D r k m n w' j := by
    simpa [line,no] using c
  exact (op_inj (op_inj (op_inj e).2).1).2

theorem some_stage (k j : N M) : ∃ i : N M, k ≤ i ∧ j < i := by
  rcases total k (S j) with l|g
  · exact ⟨S j,l,next j⟩
  · exact ⟨k,.inl rfl,IU823FO.trans (next j) g⟩

theorem stage_digit_readback {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D w w' : M.obj} {r i n k j : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r))
    (hw : Word (Alphabet P B C E D r) n w) (hw' : Word (Alphabet P B C E D r) n w')
    (kn : k < n) (ji : j < i)
    (same : mainWord P L W B C E D r i i n w = mainWord P L W B C E D r i i n w') :
    digitAt P L W B C E D r (readName P B C E D r (read M w k.v)) j =
      digitAt P L W B C E D r (readName P B C E D r (read M w' k.v)) j := by
  let a := messageNum P L W B C E D r i i n w
  let b := messageNum P L W B C E D r i i n w'
  let u := rungIndex P L r j
  let s := rungIndex P L r i
  let l := plus (lo (messageNum P L W B C E D r i i k w)) j
  let l' := plus (lo (messageNum P L W B C E D r i i k w')) j
  have ee : l = l' := congrArg (fun x => plus x j) (message_length_eq P L W B C E D r i i k w w')
  have lb : l < lo a := message_position P L W B C E D r i i n w kn ji
  have lb' : l' < lo b := message_position P L W B C E D r i i n w' kn ji
  have aa := (word_at_spec P B C E D s a).2 l.v lb
  have bb := (word_at_spec P B C E D s b).2 l'.v lb'
  have h : wordAt P B C E D s a = wordAt P B C E D s b := same
  rw [h,ee] at aa
  have both : symbolAt P B C E D s (look a l) = symbolAt P B C E D s (look b l') := by
    have eq : asN M l'.v = l := (asN_v l').trans ee.symm
    rw [eq] at aa
    rw [asN_v] at bb
    exact aa.symm.trans bb
  have safe (k : N M) (hk : k < i) : k ≤ i := le_of_lt hk
  obtain ⟨x,ox,hx⟩ := message_reads ha lad diagram ra lr hw safe kn ji
  obtain ⟨y,oy,hy⟩ := message_reads ha lad diagram ra lr hw' safe kn ji
  have us := rung_mono ha lad diagram ra lr (le_of_lt ji)
  have ua := (rung_actual ha lad diagram ra lr j).2.1
  have sa := (rung_actual ha lad diagram ra lr i).2.1
  exact ox.trans (((lift_value_eq ha ua sa us x y).mp (hx.symm.trans (both.trans hy))).trans oy.symm)

/-- The last-start decomposition plus all original rung coordinates
    recovers the entire chosen finite limit word and not just its tags. -/
theorem full_logical_limit_recovery {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) {D old old' w w' : M.obj} (dx : M.mem D P.X)
    {r k m n k' m' n' : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r))
    (hw : Word (Alphabet P B C E D r) n w) (hw' : Word (Alphabet P B C E D r) n' w')
    (equal : extendLine P L W B C E D r k m n old w = extendLine P L W B C E D r k' m' n' old' w') :
    k = k' ∧ m = m' ∧ n = n' ∧ w = w' ∧ ∀ j : N M, j < k → read M old j.v = read M old' j.v := by
  obtain ⟨ek,em,tagEq⟩ := recover_last_start equal
  have en := congrArg lo tagEq
  have e (t : N M) (u : M.obj) : lo (tags P B C E D r t u) = t := lo_tab _ _
  rw [e,e] at en
  refine ⟨ek,em,en,?_,?_⟩
  · subst k'
    subst m'
    subst n'
    apply IU311Internal.On.ext hw.1 hw'.1
    intro x hx
    let j : N M := ⟨x,IU311Internal.bounded_nat _ _ hx⟩
    let q := readName P B C E D r (read M w j.v)
    let q' := readName P B C E D r (read M w' j.v)
    have spec := (read_name_spec ra lr (hw.2 x hx)).1
    have spec' := (read_name_spec ra lr (hw'.2 x hx)).1
    have te : tag q = tag q' := by
      have a := tags_read (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (w:=w) (r:=r) (j:=j) hx
      have b := tags_read (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (w:=w') (r:=r) (j:=j) hx
      rw [tagEq] at a
      exact a.symm.trans b
    have ds : ∀ t, digitAt P L W B C E D r q t = digitAt P L W B C E D r q' t := by
      intro t
      obtain ⟨i,ki,ti⟩ := some_stage k t
      exact stage_digit_readback ha lad diagram ra lr hw hw' (k:=j) hx ti
        (at_main_word_equal ki equal)
    exact spec.2.trans (((letter_code_reflects ha lad diagram tw dx ra lr spec.1 spec'.1).mp ⟨te,ds⟩).trans
      spec'.2.symm)
  · intro j small
    have a := (extend_line_spec P L W B C E D r k m n old w).2 j
    have b := (extend_line_spec P L W B C E D r k' m' n' old' w').2 j
    have small' : j < k' := ek ▸ small
    rw [equal,b] at a
    simpa [line,small,small'] using a.symm

end IU4101LimitBranchInjective
