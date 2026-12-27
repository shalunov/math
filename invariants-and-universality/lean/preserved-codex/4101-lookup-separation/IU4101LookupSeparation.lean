import IU4101LookupBank

open IU16410 IU823FO IU4101LookupBank Classical
noncomputable section
namespace IU4101LookupSeparation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

def form (t : N M) := cp (IU823FO.bool (lo t)) (hi t)

theorem form_code {t : Γ → N M} (dt : Num A t) :
    Num A (fun x => form (t x)) := by
  unfold form IU823FO.bool
  exact (Num.cond (dt.lo.eq (Num.const 0)) (Num.const 0) (Num.const 1)).cp dt.hi

theorem large_field_exact {n s t : N M} (hs : hi s < n) (ht : hi t < n) :
    field n s = field n t ↔ form s = form t := by
  unfold field form IU823FO.bool
  by_cases a : lo s = 0 <;> by_cases b : lo t = 0 <;> simp only [a,b,ite_true,ite_false]
  · exact ⟨fun e => congrArg (cp 0) e,fun e => (cp_inj e).2⟩
  · constructor
    · intro e
      exact ((nlt (leP _ _)) (e ▸ hs)).elim
    · intro e
      exact (nz (cp_inj e).1.symm).elim
  · constructor
    · intro e
      exact ((nlt (leP _ _)) (e.symm ▸ ht)).elim
    · intro e
      exact (nz (cp_inj e).1).elim
  · exact ⟨fun e => congrArg (cp 1) (cancel e),fun e => congrArg (plus n) (cp_inj e).2⟩

def height (t : N M) := stack (fun j => hi (look t j)) (lo t)

theorem height_code {t : Γ → N M} (dt : Num A t) :
    Num A (fun x => height (t x)) := by
  have h := (dt.lo.tab (show FnV A (fun x j => hi (look (t x) j)) from
    (dt.up.look (Num.norm (V.last A))).hi)).hi
  simpa only [tab,hi_cp,height] using h

theorem height_bound (t : N M) {j : N M} (h : j < lo t) :
    hi (look t j) ≤ height t := by
  exact stack_traces_bound (f:=fun j => hi (look t j))
    (graph_exists (((Num.const t).look (Num.norm (V.root M))).hi)) h

def ceiling (w : N M) := stack (fun j => height (pattern w j)) (lo w)

theorem all_fields_small (w n : N M) (large : ceiling w < n) {i j : N M}
    (iw : i < lo w) (ij : j < lo (pattern w i)) :
    hi (look (pattern w i) j) < n := by
  have h := stack_traces_bound (f:=fun k => height (pattern w k))
    (graph_exists (height_code (((Num.const w).look (Num.norm (V.root M))).lo))) iw
  exact llt (ll (height_bound _ ij) h) large

def DistinctWords (s t : N M) : Prop :=
  lo s ≠ lo t ∨ ∃ i : N M, i < lo s ∧ i < lo t ∧ form (look s i) ≠ form (look t i)

theorem numeric_separates {n s t : N M}
    (sh : ∀ i : N M, i < lo s → hi (look s i) < n)
    (th : ∀ i : N M, i < lo t → hi (look t i) < n)
    (dist : DistinctWords s t) : index n s ≠ index n t := by
  intro e
  rcases dist with len|⟨i,is,it,di⟩
  · apply len
    exact (lo_tab _ _).symm.trans ((congrArg lo e).trans (lo_tab _ _))
  · apply di
    have s' := look_tab (a:=fun j => field n (look s j)) (graph_exists (field_code (Num.const n)
      ((Num.const s).look (Num.norm (V.root M))))) is
    have t' := look_tab (a:=fun j => field n (look t j)) (graph_exists (field_code (Num.const n)
      ((Num.const t).look (Num.norm (V.root M))))) it
    exact (large_field_exact (sh i is) (th i it)).mp
      (s'.symm.trans ((congrArg (fun w => look w i) e).trans t'))

/-- Finite distinguishing witnesses in the tagged integer addresses
    imply actual eventual no-collision at every internally large trial.
    In particular the already-fixed lookup may be used without assuming
    its own separation hypothesis on evaluated requests. -/
theorem lawful_from_visible_distinctions (w : N M)
    (var : ∀ i : N M, i < lo w → Variable (pattern w i))
    (dist : ∀ i j : N M, i < lo w → j < lo w → i ≠ j →
      DistinctWords (pattern w i) (pattern w j)) :
    Lawful w := by
  refine ⟨var,ceiling w,fun n large i j iw jw eq => ?_⟩
  exact Classical.byContradiction (fun ne =>
    numeric_separates (fun _ p => all_fields_small w n large iw p)
      (fun _ p => all_fields_small w n large jw p) (dist i j iw jw ne) eq)


theorem actual_lookup_from_visible_distinctions (M : Model.{u}) :
    ∃ r : Real M, ∀ w p b : N M,
      (∀ i : N M, i < lo w → Variable (pattern w i)) →
      (∀ i j : N M, i < lo w → j < lo w → i ≠ j →
        DistinctWords (pattern w i) (pattern w j)) →
      ∃ n : N M, lo n = p ∧ b < n ∧
        ∀ j : N M, j < lo w → bit r (address w n j) = desired w j := by
  obtain ⟨r,h⟩ := actual_lookup_table M
  exact ⟨r,fun w p b var dist => h w p b (lawful_from_visible_distinctions w var dist)⟩

/-- The first ordinary vertex extension will use two groups (below and
    above). Their original rank numbers are literal constant first
    fields, so two requests across the groups cannot collide. -/
theorem rank_field_separates {s t : N M} (sp : 0 < lo s) (tp : 0 < lo t)
    (si : lo (look s 0) = 0) (ti : lo (look t 0) = 0)
    (ranks : hi (look s 0) ≠ hi (look t 0)) : DistinctWords s t := by
  refine .inr ⟨0,sp,tp,?_⟩
  intro e
  unfold form IU823FO.bool at e
  rw [si,ti] at e
  exact ranks (cp_inj e).2

/-- Changing a visible offset in one actual variable position separates
    the whole template, regardless of other restrictions in the word. -/
theorem visible_offset_separates {s t i : N M} (sp : i < lo s) (tp : i < lo t)
    (offsets : hi (look s i) ≠ hi (look t i)) : DistinctWords s t := by
  exact .inr ⟨i,sp,tp,fun eq => offsets (cp_inj eq).2⟩


def rowMismatch (rows : Fn M) (i j k : N M) := rows (cp i k) ≠ rows (cp j k)

def firstMismatch (rows : Fn M) (i j : N M) :=
  pick 0 (TraceP.Least (rowMismatch rows i j))

theorem mismatch_code {rows : Γ → Fn M} (rr : FnV A rows)
    {i j k : Γ → N M} (di : Num A i) (dj : Num A j) (dk : Num A k) :
    D A (fun t => rowMismatch (rows t) (i t) (j t) (k t)) := by
  exact ((rr.call (di.cp dk)).eq (rr.call (dj.cp dk))).neg

theorem first_mismatch_code {rows : Γ → Fn M} (rr : FnV A rows)
    {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun t => firstMismatch (rows t) (i t) (j t)) := by
  unfold firstMismatch TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  exact (mismatch_code rr.up di.up dj.up k).and <|
    D.allN (let m := Num.norm (V.last A.up);
      (m.lt k.up).imp (mismatch_code rr.up.up di.up.up dj.up.up m).neg)

theorem first_mismatch_success {rows : Fn M} (rr : Inside rows)
    {i j : N M} (h : ∃ k : N M, rowMismatch rows i j k) :
    rowMismatch rows i j (firstMismatch rows i j) := by
  obtain ⟨k,hk⟩ := TraceP.least_exists
    (mismatch_code (FnV.fixed rr) (Num.const i) (Num.const j) (Num.norm (V.root M))) h
  have e : firstMismatch rows i j = k :=
    pick_spec hk (fun _ h' => anti (TraceP.Least.le h' hk.1) (TraceP.Least.le hk h'.1))
  exact e.symm ▸ hk.1

def rowBound (rows : Fn M) (len i : N M) :=
  stack (fun j => firstMismatch rows i j) len

theorem row_bound_code {rows : Γ → Fn M} (rr : FnV A rows)
    {len i : Γ → N M} (dl : Num A len) (di : Num A i) :
    Num A (fun t => rowBound (rows t) (len t) (i t)) := by
  have b := (dl.tab (show FnV A (fun t j => firstMismatch (rows t) (i t) j) from
    first_mismatch_code rr.up di.up (Num.norm (V.last A)))).hi
  simpa only [tab,hi_cp,rowBound] using b

/-- For arbitrary internally finite many actually coded successor
    observation rows, a single internally finite initial word suffices
    to retain every difference. Applies to the tag/function word in the
    extension argument when the observation table has been constructed,
    including nonstandard roster sizes. -/
theorem finite_visible_restriction {rows : Fn M} (rr : Inside rows) (len : N M) :
    ∃ cutoff : N M, ∀ i j : N M, i < len → j < len →
      ((∀ k : N M, k < cutoff → rows (cp i k) = rows (cp j k)) ↔
        ∀ k : N M, rows (cp i k) = rows (cp j k)) := by
  let b := stack (fun i => rowBound rows len i) len
  have out := graph_exists (t:=fun i => rowBound rows len i)
    (row_bound_code (FnV.fixed rr) (Num.const len) (Num.norm (V.root M)))
  refine ⟨S b,fun i j il jl => ⟨fun cmp k => ?_,fun cmp i _ => cmp i⟩⟩
  have inn := graph_exists (t:=fun k => firstMismatch rows i k)
    (first_mismatch_code (FnV.fixed rr) (Num.const i) (Num.norm (V.root M)))
  have ub : firstMismatch rows i j ≤ b :=
    ll (stack_traces_bound inn jl) (stack_traces_bound out il)
  exact Classical.byContradiction (fun no =>
    first_mismatch_success rr ⟨k,no⟩ (cmp _ (ltS.mpr ub)))

end IU4101LookupSeparation
