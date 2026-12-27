import IU4101LimitMessages

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitAlphabet IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords
open IU4101RawPayload IU4101LimitLocation IU4101OrderedNumericWords IU4101ParentedChildren IU4101SuccessorRecords
open IU4101LimitMessages IU4102.Native Classical
noncomputable section
namespace IU4101LimitFreeBranch
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 45000000
set_option maxRecDepth 15000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def tags (P : RawPlan M) (B C E D : M.obj) (r n : N M) (w : M.obj) :=
  tab n (fun j => tag (readName P B C E D r (read M w j.v)))

theorem tags_code (P : RawPlan M) (B C E : M.obj) {D w : Γ → M.obj} {r n : Γ → N M}
    (dD : V A D) (dr : Num A r) (dn : Num A n) (dw : V A w) :
    Num A (fun x => tags P B C E (D x) (r x) (n x) (w x)) :=
  dn.tab (tag_code (read_name_code P B C E dD.up dr.up (dw.up.rd (Num.norm (V.last A)).v)))

theorem tags_read {P : RawPlan M} {B C E D w : M.obj} {r n j : N M} (hj : j < n) :
    look (tags P B C E D r n w) j = tag (readName P B C E D r (read M w j.v)) :=
  look_tab (a:=fun k => tag (readName P B C E D r (read M w k.v)))
    (graph_exists (tag_code (read_name_code P B C E (V.const D) (Num.const r)
      ((V.const w).rd (Num.norm (V.root M)).v)))) hj

def beginMessage (m ts : N M) := cp 0 (cp m ts)
def continueMessage (M : Model.{u}) := cp (1 : N M) 0

theorem begin_not_continue (m ts : N M) : beginMessage m ts ≠ continueMessage M := by
  intro e
  have eq := congrArg lo e
  rw [beginMessage,continueMessage,lo_cp,lo_cp] at eq
  exact nz eq.symm

theorem begin_inj {m ts m' ts' : N M} (h : beginMessage m ts = beginMessage m' ts') :
    m = m' ∧ ts = ts' := by
  have a := congrArg (fun j => lo (hi j)) h
  have b := congrArg (fun j => hi (hi j)) h
  exact ⟨by simpa only [beginMessage,lo_cp,hi_cp] using a,
    by simpa only [beginMessage,hi_cp] using b⟩

def numeral (P : RawPlan M) (B C E D : M.obj) (r k m n : N M) (w : M.obj) (j : N M) :=
  if j = k then beginMessage m (tags P B C E D r n w) else continueMessage M

theorem numeral_code (P : RawPlan M) (B C E : M.obj) {D w : Γ → M.obj}
    {r k m n j : Γ → N M} (dD : V A D) (dw : V A w) (dr : Num A r)
    (dk : Num A k) (dm : Num A m) (dn : Num A n) (dj : Num A j) :
    Num A (fun x => numeral P B C E (D x) (r x) (k x) (m x) (n x) (w x) (j x)) :=
  Num.cond (dj.eq dk) ((Num.const 0).cp (dm.cp (tags_code P B C E dD dr dn dw)))
    (Num.const (continueMessage M))

def freshRecord (P : RawPlan M) (L W B C E D : M.obj) (r k m n : N M) (w : M.obj) (j : N M) :=
  let body := mainWord P L W B C E D r j j n w
  let words := lo (messageNum P L W B C E D r j j n w)
  let number := numeral P B C E D r k m n w j
  M.ordered number.v (M.ordered (M.ordered words.v body) (M.ordered (0 : N M).v M.empty))

theorem fresh_record_code (P : RawPlan M) (L W B C E : M.obj)
    {D w : Γ → M.obj} {r k m n j : Γ → N M} (dD : V A D) (dw : V A w)
    (dr : Num A r) (dk : Num A k) (dm : Num A m) (dn : Num A n) (dj : Num A j) :
    V A (fun x => freshRecord P L W B C E (D x) (r x) (k x) (m x) (n x) (w x) (j x)) :=
  (numeral_code P B C E dD dw dr dk dm dn dj).v.ord
    (((message_num_code P L W B C E dD dw dr dj dj dn).lo.v.ord
      (main_word_code P L W B C E dD dw dr dj dj dn)).ord (V.const (M.ordered (0 : N M).v M.empty)))

theorem fresh_record_valid (P : RawPlan M) (L W B C E D : M.obj) (r : N M)
    (k m n : N M) (w : M.obj) (j s : N M) :
    LogicalRecord P B C E D s (rungIndex P L r j) (freshRecord P L W B C E D r k m n w j) :=
  no_triples_record (main_word_typed P L W B C E D r j j n w) _

def line (P : RawPlan M) (L W B C E D : M.obj) (r k m n : N M) (old w : M.obj) (j : N M) :=
  if j < k then read M old j.v else freshRecord P L W B C E D r k m n w j

theorem line_code (P : RawPlan M) (L W B C E : M.obj)
    {D old w : Γ → M.obj} {r k m n j : Γ → N M} (dD : V A D) (dOld : V A old) (dw : V A w)
    (dr : Num A r) (dk : Num A k) (dm : Num A m) (dn : Num A n) (dj : Num A j) :
    V A (fun x => line P L W B C E (D x) (r x) (k x) (m x) (n x) (old x) (w x) (j x)) :=
  V.ite (dj.lt dk) (dOld.rd dj.v) (fresh_record_code P L W B C E dD dw dr dk dm dn dj)

def extendLine (P : RawPlan M) (L W B C E D : M.obj) (r k m n : N M) (old w : M.obj) :=
  IU311Internal.tab M M.omega (fun j => line P L W B C E D r k m n old w (asN M j))

theorem extend_line_spec (P : RawPlan M) (L W B C E D : M.obj) (r k m n : N M) (old w : M.obj) :
    IU311Internal.On M M.omega (extendLine P L W B C E D r k m n old w) ∧
      ∀ j : N M, read M (extendLine P L W B C E D r k m n old w) j.v =
        line P L W B C E D r k m n old w j := by
  obtain ⟨g,rd⟩ := IU311Internal.tab_spec M.omega (line_code P L W B C E (V.const D)
    (V.const old) (V.const w) (Num.const r) (Num.const k) (Num.const m) (Num.const n) (Num.norm (V.root M)))
  exact ⟨g,fun j => by simpa only [extendLine,asN_v] using rd j.v j.ok⟩

/-- Actual model-internal infinite path of logical records. At every
    already reserved native finite prefix, retain exactly those records;
    begin the new message at its first free depth and continue without
    adding records to any earlier roster. Every new local record is
    already in the exhaustive successor roster. This does not reindex
    the logical tree into an arbitrary physical dense open set. -/
theorem actual_free_logical_line (P : RawPlan M) (L W B C E D : M.obj) (r k m n : N M) (old w : M.obj)
    (keys : N M → N M)
    (oldPrefix : ∀ j : N M, j < k → LogicalRecord P B C E D (keys j) (rungIndex P L r j) (read M old j.v)) :
    let f := extendLine P L W B C E D r k m n old w
    IU311Internal.On M M.omega f ∧
      (∀ j : N M, LogicalRecord P B C E D (keys j) (rungIndex P L r j) (read M f j.v)) ∧
      (∀ j : N M, j < k → read M f j.v = read M old j.v) ∧
      (∀ j : N M, k ≤ j → read M f j.v = freshRecord P L W B C E D r k m n w j) := by
  obtain ⟨g,rd⟩ := extend_line_spec P L W B C E D r k m n old w
  change IU311Internal.On M M.omega (extendLine P L W B C E D r k m n old w) ∧ _
  refine ⟨g,fun j => ?_,fun j h => ?_,fun j h => ?_⟩
  · rw [rd]
    by_cases lt : j < k
    · simpa [line,lt] using oldPrefix j lt
    · simpa [line,lt] using fresh_record_valid P L W B C E D r k m n w j (keys j)
  · rw [rd]
    simp [line,h]
  · rw [rd]
    have no : ¬ j < k := fun t => (h.elim (fun e => (ne_of_lt t) e.symm)
      (fun z => ne_of_lt (IU823FO.trans z t) rfl))
    simp [line,no]

theorem tree_numeral {P : RawPlan M} {L W B C E D old w : M.obj} {r k m n j : N M} (h : k ≤ j) :
    keyOf M (read M (extendLine P L W B C E D r k m n old w) j.v) =
      (numeral P B C E D r k m n w j).v := by
  have rd := (extend_line_spec P L W B C E D r k m n old w).2 j
  rw [rd,line]
  have no : ¬ j < k := fun t => (h.elim (fun e => (ne_of_lt t) e.symm)
    (fun z => ne_of_lt (IU823FO.trans z t) rfl))
  simp [no,freshRecord,key_of_ordered]

/-- Recover the last start depth, start numeral and the full ordered
    discrete tag word from the formed branch, even when the old
    prefix itself already had recorded start messages. -/
theorem recover_last_start {P : RawPlan M} {L W B C E D old old' w w' : M.obj}
    {r k m n k' m' n' : N M}
    (eq : extendLine P L W B C E D r k m n old w =
      extendLine P L W B C E D r k' m' n' old' w') :
    k = k' ∧ m = m' ∧ tags P B C E D r n w = tags P B C E D r n' w' := by
  have ke : k = k' := by
    rcases total k k' with (e|lt)|lt
    · exact e
    · have x := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
        (old:=old) (w:=w) (r:=r) (k:=k) (m:=m) (n:=n) (j:=k') (.inr lt)
      have y := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
        (old:=old') (w:=w') (r:=r) (k:=k') (m:=m') (n:=n') (j:=k') (.inl rfl)
      rw [eq,y] at x
      have bad : beginMessage m' (tags P B C E D r n' w') = continueMessage M := by
        apply N.ext
        simpa [numeral,Ne.symm (ne_of_lt lt)] using x
      exact (begin_not_continue _ _ bad).elim
    · have x := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
        (old:=old) (w:=w) (r:=r) (k:=k) (m:=m) (n:=n) (j:=k) (.inl rfl)
      have y := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
        (old:=old') (w:=w') (r:=r) (k:=k') (m:=m') (n:=n') (j:=k) (.inr lt)
      rw [eq,y] at x
      have bad : beginMessage m (tags P B C E D r n w) = continueMessage M := by
        apply N.ext
        simpa [numeral,Ne.symm (ne_of_lt lt)] using x.symm
      exact (begin_not_continue _ _ bad).elim
  subst k'
  have x := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
      (old:=old) (w:=w) (r:=r) (k:=k) (m:=m) (n:=n) (j:=k) (.inl rfl)
  have y := tree_numeral (P:=P) (L:=L) (W:=W) (B:=B) (C:=C) (E:=E) (D:=D)
      (old:=old') (w:=w') (r:=r) (k:=k) (m:=m') (n:=n') (j:=k) (.inl rfl)
  rw [eq,y] at x
  exact ⟨rfl,begin_inj (N.ext (by simpa [numeral] using x.symm))⟩

end IU4101LimitFreeBranch
