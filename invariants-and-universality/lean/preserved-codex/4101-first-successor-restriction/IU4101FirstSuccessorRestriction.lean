import IU4101FirstSuccessorRecords
import IU4101SingleMatching

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101FirstSuccessorObservation
open IU4101BottomWords IU4101BottomRecords IU4101LookupSeparation IU4101DenseMixed Classical
noncomputable section
namespace IU4101FirstSuccessorRestriction
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def tag (p : M.obj) := asN M (IU311Internal.firstCode M p)
def value (p : M.obj) := IU311Internal.secondCode M p

def digit (p e : M.obj) :=
  if tag p = (0 : N M) then 0
  else if tag p = (1 : N M) then (if value p = e then 1 else 0)
  else (if M.mem e (value p) then S (1 : N M) else 0)

def profile (p e : M.obj) := cp (tag p) (digit p e)

theorem digit_code {p e : Γ → M.obj} (dp : V A p) (de : V A e) :
    Num A (fun t => digit (p t) (e t)) := by
  unfold digit tag value
  let tp := Num.norm (IU311Internal.vFirstCodeAll dp)
  let vp := IU311Internal.vSecondCodeAll dp
  exact Num.cond (tp.eq (Num.const 0)) (Num.const 0)
    (Num.cond (tp.eq (Num.const 1))
      (Num.cond (vp.eq de) (Num.const 1) (Num.const 0))
      (Num.cond (de.mem vp) (Num.const _) (Num.const 0)))

theorem profile_code {p e : Γ → M.obj} (dp : V A p) (de : V A e) :
    Num A (fun t => profile (p t) (e t)) :=
  (Num.norm (IU311Internal.vFirstCodeAll dp)).cp (digit_code dp de)

theorem tag_dummy : tag (dummySymbol M) = 0 := by
  unfold tag dummySymbol
  rw [IU311Internal.firstCode_exact,asN_v]
theorem tag_marker (e : M.obj) : tag (markerSymbol e) = 1 := by
  unfold tag markerSymbol
  rw [IU311Internal.firstCode_exact,asN_v]
theorem tag_actual (a : M.obj) : tag (actualSymbol a) = S (1 : N M) := by
  unfold tag actualSymbol
  rw [IU311Internal.firstCode_exact,asN_v]
theorem digit_marker (v e : M.obj) :
    digit (markerSymbol v) e = (if v = e then (1 : N M) else 0) := by
  unfold digit
  rw [tag_marker,ite_eq_right nz,ite_eq_left rfl]
  unfold value markerSymbol
  rw [IU311Internal.secondCode_exact]
theorem digit_actual (a e : M.obj) :
    digit (actualSymbol a) e = (if M.mem e a then S (1 : N M) else 0) := by
  unfold digit
  have h : (S (1 : N M)) ≠ (1 : N M) := (ne_of_lt (next (1 : N M))).symm
  rw [tag_actual,ite_eq_right (sn _),ite_eq_right h]
  unfold value actualSymbol
  rw [IU311Internal.secondCode_exact]

/-- Literal discrete tag and complete test on genuine lower names
    distinguish every two symbols in the actual first-successor alphabet.
    Actual selected sets may come from different physical masks. -/
theorem same_profile_iff (z i D : M.obj) {p q : M.obj}
    (hp : Symbol z i D p) (hq : Symbol z i D q) :
    (∀ e, letters z D e → profile p e = profile q e) ↔ p = q := by
  constructor
  · intro eq
    have test : letters z D (dummy M).v := ⟨0,(congrArg Real.v (name_read_dummy z D)).symm⟩
    have tagEq : tag p = tag q := (cp_inj (eq _ test)).1
    have h12 : (1 : N M) ≠ S (1 : N M) := ne_of_lt (next (1 : N M))
    rcases hp with rfl|⟨v,hv,rfl⟩|⟨S₀,_,rfl⟩ <;>
      rcases hq with rfl|⟨w,hw,rfl⟩|⟨T,_,rfl⟩
    · rfl
    · rw [tag_dummy,tag_marker] at tagEq
      exact (nz tagEq.symm).elim
    · rw [tag_dummy,tag_actual] at tagEq
      exact (sn _ tagEq.symm).elim
    · rw [tag_marker,tag_dummy] at tagEq
      exact (nz tagEq).elim
    · have ep := (cp_inj (eq v hv)).2
      rw [digit_marker,digit_marker,ite_eq_left rfl] at ep
      by_cases e : w = v
      · rw [e]
      · rw [ite_eq_right e] at ep
        exact (nz ep).elim
    · rw [tag_marker,tag_actual] at tagEq
      exact (h12 tagEq).elim
    · rw [tag_actual,tag_dummy] at tagEq
      exact (sn _ tagEq).elim
    · rw [tag_actual,tag_marker] at tagEq
      exact (h12 tagEq.symm).elim
    · apply congrArg actualSymbol
      apply M.ext
      intro e
      have isLetter {m : M.obj} (he : M.mem e (selectedLetterSet z D m)) : letters z D e := by
        obtain ⟨k,_,ke⟩ := (selected_letter_mem _ _ _ _).mp he
        exact ⟨S k,ke⟩
      constructor
      · intro ins
        have dd := (cp_inj (eq e (isLetter ins))).2
        rw [digit_actual,digit_actual,ite_eq_left ins] at dd
        exact Classical.byContradiction (fun n => (sn _) (dd.trans (ite_eq_right n)))
      · intro ins
        have dd := (cp_inj (eq e (isLetter ins))).2
        rw [digit_actual,digit_actual,ite_eq_left ins] at dd
        exact Classical.byContradiction (fun n => (sn _) (dd.symm.trans (ite_eq_right n)))
  · rintro rfl
    exact fun _ _ => rfl


def vec (z D p : M.obj) (u : N M) :=
  tab (lo u) (fun j => digit p (nameAt z D (look u j)).v)

def restriction (z D p : M.obj) (u : N M) :=
  cp (tag p) (vec z D p u)

theorem restriction_code {z D p : Γ → M.obj} {u : Γ → N M}
    (dz : V A z) (dd : V A D) (dp : V A p) (du : Num A u) :
    Num A (fun t => restriction (z t) (D t) (p t) (u t)) :=
  (Num.norm (IU311Internal.vFirstCodeAll dp)).cp
    (du.lo.tab (show FnV A (fun t j => digit (p t) (nameAt (z t) (D t) (look (u t) j)).v) from
      digit_code dp.up ((name_at_code dz.up dd.up (du.up.look (Num.norm (V.last A)))).v)))

theorem vec_read (z D p : M.obj) {u j : N M} (h : j < lo u) :
    look (vec z D p u) j = digit p (nameAt z D (look u j)).v := by
  exact look_tab (a:=fun i => digit p (nameAt z D (look u i)).v)
    (graph_exists (digit_code (V.const p) ((name_at_code (V.const z) (V.const D)
      ((Num.const u).look (Num.norm (V.root M)))).v))) h

theorem restriction_readback (z D p q : M.obj) (u : N M)
    (eq : restriction z D p u = restriction z D q u) :
    tag p = tag q ∧ ∀ j : N M, j < lo u →
      digit p (nameAt z D (look u j)).v = digit q (nameAt z D (look u j)).v := by
  obtain ⟨tags,ve⟩ := cp_inj eq
  exact ⟨tags,fun j hj => (vec_read _ _ _ hj).symm.trans ((congrArg (fun w => look w j) ve).trans
    (vec_read _ _ _ hj))⟩

def keyVisible (T U : M.obj) (n j : N M) :=
  ∃ k : N M, k < n ∧ read M U k.v = key (read M T j.v)

theorem visible_code {T U : Γ → M.obj} {n j : Γ → N M}
    (dT : V A T) (dU : V A U) (dn : Num A n) (dj : Num A j) :
    IU823FO.D A (fun t => keyVisible (T t) (U t) (n t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt dn.up).and ((dU.up.rd k.v).eq (IU311Internal.vFirstCodeAll (dT.up.rd dj.up.v)))

def retainStep (T U : M.obj) (n j a : N M) :=
  if keyVisible T U n j then IU4101SingleMatching.appendPair a j 0 else a

theorem retain_step_code {T U : Γ → M.obj} {n j a : Γ → N M}
    (dT : V A T) (dU : V A U) (dn : Num A n) (dj : Num A j) (da : Num A a) :
    Num A (fun t => retainStep (T t) (U t) (n t) (j t) (a t)) :=
  Num.cond (visible_code dT dU dn dj) (IU4101SingleMatching.append_code da dj (Num.const 0)) da

def retained (T U : M.obj) (n r : N M) := iter 0 (retainStep T U n) r

theorem retained_code {T U : Γ → M.obj} {n r : Γ → N M}
    (dT : V A T) (dU : V A U) (dn : Num A n) (dr : Num A r) :
    Num A (fun t => retained (T t) (U t) (n t) (r t)) :=
  (Num.const 0).iter dr (retain_step_code dT.up.up dU.up.up dn.up.up
    (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem retain_succ (T U : M.obj) (n r : N M) :
    retained T U n (S r) = retainStep T U n r (retained T U n r) := by
  exact iter_succ 0 (fun a b => retain_step_code (V.const T) (V.const U) (Num.const n) a b) r

/-- The actual internal traversal retains precisely the triple keys
    occurring in the lower word; it uses literal value equality and
    returns their original physical positions. -/
theorem retained_exact (T U : M.obj) (n r j k : N M) :
    IU4101SingleMatching.Meets (retained T U n r) j k ↔
      j < r ∧ keyVisible T U n j ∧ k = 0 := by
  let Q (r : N M) := IU4101SingleMatching.Meets (retained T U n r) j k ↔
    j < r ∧ keyVisible T U n j ∧ k = 0
  suffices h : Q r from h
  apply IU823FO.D.ind (r:=Q) _ _ _ r
  · exact (IU4101SingleMatching.meets_code (retained_code (V.const T) (V.const U)
      (Num.const n) (Num.norm (V.root M))) (Num.const j) (Num.const k)).iff
        (((Num.const j).lt (Num.norm (V.root M))).and
          ((visible_code (V.const T) (V.const U) (Num.const n) (Num.const j)).and
            ((Num.const k).eq (Num.const 0))))
  · exact ⟨fun ⟨l,h,_⟩ => (lt0 l (by
      simpa only [retained,iter_zero 0 (fun a b => retain_step_code (V.const T) (V.const U)
        (Num.const n) a b),lo_zero] using h)).elim,
      fun h => (lt0 j h.1).elim⟩
  · intro r ih
    simp only [Q] at ih ⊢
    rw [retain_succ,retainStep,ltS]
    by_cases h : keyVisible T U n r
    · rw [ite_eq_left h,IU4101SingleMatching.meets_append,ih]
      constructor
      · rintro (⟨jr,jv,kz⟩|⟨rfl,kz⟩)
        · exact ⟨le_of_lt jr,jv,kz⟩
        · exact ⟨IU823FO.refl _,h,kz⟩
      · rintro ⟨jle,jv,kz⟩
        rcases (ltS.mp (ltS.mpr jle)) with q | q
        · exact .inr ⟨q,kz⟩
        · exact .inl ⟨q,jv,kz⟩
    · rw [ite_eq_right h,ih]
      constructor
      · exact fun ⟨jr,jv,kz⟩ => ⟨le_of_lt jr,jv,kz⟩
      · rintro ⟨jle,jv,kz⟩
        rcases (ltS.mp (ltS.mpr jle)) with q | q
        · exact (h (q ▸ jv)).elim
        · exact ⟨q,jv,kz⟩


theorem append_length (a j : N M) :
    lo (IU4101SingleMatching.appendPair a j 0) = S (lo a) := by
  unfold IU4101SingleMatching.appendPair
  rw [lo_tab]

theorem append_final (a j : N M) :
    look (IU4101SingleMatching.appendPair a j 0) (lo a) = cp j 0 := by
  let f (k : N M) := if k < lo a then look a k else cp j 0
  have rep : Inside f :=
    graph_exists (Num.cond ((Num.norm (V.root M)).lt (Num.const (lo a)))
      ((Num.const a).look (Num.norm (V.root M))) (Num.const (cp j 0)))
  change look (tab (S (lo a)) f) (lo a) = _
  rw [look_tab rep (next _),show f (lo a) = cp j 0 from ite_eq_right (nlt (IU823FO.refl _))]

theorem retained_in_order (T U : M.obj) (n r : N M) :
    ∀ a b : N M, a < b → b < lo (retained T U n r) →
      lo (look (retained T U n r) a) < lo (look (retained T U n r) b) := by
  let P (r : N M) := ∀ a b : N M, a < b → b < lo (retained T U n r) →
    lo (look (retained T U n r) a) < lo (look (retained T U n r) b)
  suffices h : P r from h
  apply IU823FO.D.ind (r:=P) _ _ _ r
  · apply IU823FO.D.allN
    apply IU823FO.D.allN
    let a := (Num.norm (V.last (base M))).up
    let b := Num.norm (V.last (base M).up)
    let q := retained_code (V.const T) (V.const U) (Num.const n) (Num.norm (V.root M))
    exact (a.lt b).imp ((b.lt q.up.up.lo).imp ((q.up.up.look a).lo.lt (q.up.up.look b).lo))
  · intro a b _ h
    have e : retained T U n 0 = 0 :=
      iter_zero 0 (fun a b => retain_step_code (V.const T) (V.const U) (Num.const n) a b)
    rw [e,lo_zero] at h
    exact (lt0 _ h).elim
  · intro r ih a b ab bl
    have ih' := ih a b ab
    rw [retain_succ,retainStep] at bl ⊢
    by_cases use : keyVisible T U n r
    · rw [ite_eq_left use,append_length] at bl
      rw [ite_eq_left use]
      rcases ltS.mp bl with rfl|bh
      · have pre := IU4101SingleMatching.append_pre (retained T U n r) r 0
        rw [← pre.2 a ab,append_final,lo_cp]
        have m : IU4101SingleMatching.Meets (retained T U n r)
            (lo (look (retained T U n r) a)) (hi (look (retained T U n r) a)) :=
          ⟨a,ab,(pair_split (look (retained T U n r) a)).symm⟩
        exact ((retained_exact _ _ _ _ _ _).mp m).1
      · have pre := IU4101SingleMatching.append_pre (retained T U n r) r 0
        rw [← pre.2 _ (IU823FO.trans ab bh),← pre.2 _ bh]
        exact ih' bh
    · rw [ite_eq_right use] at bl ⊢
      exact ih' bl


def restrictWord (z i D : M.obj) (u v : N M) :=
  tab (lo v) (fun j => restriction z D (symbolAt z i D (look v j)) u)

theorem restrict_word_code {z i D : Γ → M.obj} {u v : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dv : Num A v) :
    Num A (fun t => restrictWord (z t) (i t) (D t) (u t) (v t)) :=
  dv.lo.tab (show FnV A (fun t j =>
    restriction (z t) (D t) (symbolAt (z t) (i t) (D t) (look (v t) j)) (u t)) from
      restriction_code dz.up dd.up
        (symbol_at_code dz.up di.up dd.up (dv.up.look (Num.norm (V.last A)))) du.up)

theorem restrict_word_read (z i D : M.obj) (u v : N M) {j : N M} (h : j < lo v) :
    look (restrictWord z i D u v) j = restriction z D (symbolAt z i D (look v j)) u := by
  exact look_tab (a:=fun k => restriction z D (symbolAt z i D (look v k)) u)
    (graph_exists (restriction_code (V.const z) (V.const D)
      (symbol_at_code (V.const z) (V.const i) (V.const D)
        ((Num.const v).look (Num.norm (V.root M)))) (Num.const u))) h

def keyPlaces (z D : M.obj) (u k : N M) :=
  tab (lo u) (fun j => if nameAt z D k = nameAt z D (look u j) then 1 else 0)

theorem places_code {z D : Γ → M.obj} {u k : Γ → N M}
    (dz : V A z) (dd : V A D) (du : Num A u) (dk : Num A k) :
    Num A (fun t => keyPlaces (z t) (D t) (u t) (k t)) := by
  refine du.lo.tab (show FnV A (fun t j =>
    if nameAt (z t) (D t) (k t) = nameAt (z t) (D t) (look (u t) j) then 1 else 0) from ?_)
  refine Num.cond (?_ : IU823FO.D A.up _) (Num.const 1) (Num.const 0)
  exact ((name_at_code dz.up dd.up dk.up).v.eq
    (name_at_code dz.up dd.up (du.up.look (Num.norm (V.last A)))).v).congr
      (fun _ => ⟨Real.ext,congrArg Real.v⟩)

theorem key_places_read (z D : M.obj) (u k : N M) {j : N M} (h : j < lo u) :
    look (keyPlaces z D u k) j = (1 : N M) ↔
      (nameAt z D k).v = (nameAt z D (look u j)).v := by
  let f (j : N M) := if nameAt z D k = nameAt z D (look u j) then (1 : N M) else 0
  have rep : Inside f := graph_exists (Num.cond
    (((name_at_code (V.const z) (V.const D) (Num.const k)).v.eq
      (name_at_code (V.const z) (V.const D) ((Num.const u).look (Num.norm (V.root M)))).v).congr
        (fun _ => ⟨Real.ext,congrArg Real.v⟩)) (Num.const 1) (Num.const 0))
  unfold keyPlaces
  rw [look_tab rep h]
  dsimp only [f]
  by_cases q : nameAt z D k = nameAt z D (look u j)
  · rw [ite_eq_left q,congrArg Real.v q]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [ite_eq_right q]
    exact ⟨fun h => (nz h.symm).elim,fun h => (q (Real.ext h)).elim⟩

def restrTriple (z i D : M.obj) (u k : N M) :=
  cp (keyPlaces z D u (lo k))
    (cp (lo (hi k)) (restrictWord z i D u (hi (hi k))))

theorem restr_triple_code {z i D : Γ → M.obj} {u k : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dk : Num A k) :
    Num A (fun t => restrTriple (z t) (i t) (D t) (u t) (k t)) :=
  (places_code dz dd du dk.lo).cp
    (dk.hi.lo.cp (restrict_word_code dz di dd du dk.hi.hi))

def trace (z i D : M.obj) (u w : N M) :=
  retained (tripleWord z i D w) (wordAt z D u) (lo u) (lo w)

theorem trace_code {z i D : Γ → M.obj} {u w : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dw : Num A w) :
    Num A (fun t => trace (z t) (i t) (D t) (u t) (w t)) :=
  retained_code (triple_word_code dz di dd dw) (word_at_code dz dd du) du.lo dw.lo

def restrictedTriples (z i D : M.obj) (u w : N M) :=
  let t := trace z i D u w
  tab (lo t) (fun j => restrTriple z i D u (look w (lo (look t j))))

theorem restricted_triples_code {z i D : Γ → M.obj} {u w : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dw : Num A w) :
    Num A (fun t => restrictedTriples (z t) (i t) (D t) (u t) (w t)) := by
  let t := trace_code dz di dd du dw
  exact t.lo.tab (show FnV A (fun a j =>
    restrTriple (z a) (i a) (D a) (u a) (look (w a) (lo (look (trace (z a) (i a) (D a) (u a) (w a)) j))))
    from restr_triple_code dz.up di.up dd.up du.up
      (dw.up.look ((t.up.look (Num.norm (V.last A))).lo)))

def restrictRecord (z i D : M.obj) (u r : N M) :=
  cp (lo r) (cp (restrictWord z i D u (lo (hi r))) (restrictedTriples z i D u (hi (hi r))))

theorem restrict_record_code {z i D : Γ → M.obj} {u r : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : Num A u) (dr : Num A r) :
    Num A (fun t => restrictRecord (z t) (i t) (D t) (u t) (r t)) :=
  dr.lo.cp ((restrict_word_code dz di dd du dr.hi.lo).cp (restricted_triples_code dz di dd du dr.hi.hi))

theorem trace_exact (z i D : M.obj) (u w j k : N M) :
    IU4101SingleMatching.Meets (trace z i D u w) j k ↔ j < lo w ∧
      (∃ s : N M, s < lo u ∧
        (nameAt z D (look u s)).v = (nameAt z D (lo (look w j))).v) ∧ k = 0 := by
  unfold trace
  rw [retained_exact]
  refine and_congr_right fun h => and_congr_left' ?_
  unfold keyVisible
  apply exists_congr
  intro s
  apply and_congr_right
  intro sh
  have he := (triple_word_spec z i D w).2 j.v h
  have hu := (word_at_is_word z D u).2 s.v sh
  rw [he,hu,asN_v,asN_v,key_at]

theorem trace_order (z i D : M.obj) (u w : N M) {a b : N M}
    (ab : a < b) (bl : b < lo (trace z i D u w)) :
    lo (look (trace z i D u w) a) < lo (look (trace z i D u w) b) :=
  retained_in_order _ _ _ _ _ _ ab bl


def constField (v : N M) := cp 0 v
def variableField (offset : N M) := cp 1 offset
def fieldCount (M : Model.{u}) := S (S (S (S (1 : N M))))

def fields (rank a len b data j : N M) :=
  if j = 0 then rank else if j = 1 then a else if j = S (1 : N M) then len
  else if j = S (S (1 : N M)) then b else data

def fieldWord (rank a len b data : N M) :=
  tab (fieldCount M) (fields rank a len b data)

theorem fields_code {rank a len b data j : Γ → N M}
    (dr : Num A rank) (da : Num A a) (dl : Num A len) (db : Num A b) (dd : Num A data) (dj : Num A j) :
    Num A (fun t => fields (rank t) (a t) (len t) (b t) (data t) (j t)) :=
  Num.cond (dj.eq (Num.const 0)) dr
    (Num.cond (dj.eq (Num.const 1)) da
      (Num.cond (dj.eq (Num.const _)) dl (Num.cond (dj.eq (Num.const _)) db dd)))

theorem field_word_code {rank a len b data : Γ → N M}
    (dr : Num A rank) (da : Num A a) (dl : Num A len) (db : Num A b) (dd : Num A data) :
    Num A (fun t => fieldWord (rank t) (a t) (len t) (b t) (data t)) :=
  (Num.const (fieldCount M)).tab (show FnV A (fun t j =>
    fields (rank t) (a t) (len t) (b t) (data t) j) from
      fields_code dr.up da.up dl.up db.up dd.up (Num.norm (V.last A)))

theorem field_read (rank a len b data : N M) {j : N M} (hj : j < fieldCount M) :
    look (fieldWord rank a len b data) j = fields rank a len b data j := by
  exact look_tab (a:=fields rank a len b data)
    (graph_exists (fields_code (Num.const rank) (Num.const a) (Num.const len)
      (Num.const b) (Num.const data) (Num.norm (V.root M)))) hj

theorem render_fields (N₀ rank a len b data : N M) :
    IU4101LookupBank.index N₀ (fieldWord rank a len b data) =
      fieldWord (IU4101LookupBank.field N₀ rank) (IU4101LookupBank.field N₀ a)
        (IU4101LookupBank.field N₀ len) (IU4101LookupBank.field N₀ b) (IU4101LookupBank.field N₀ data) := by
  unfold IU4101LookupBank.index
  have len' : lo (fieldWord rank a len b data) = fieldCount M := lo_tab _ _
  rw [len']
  unfold fieldWord
  apply IU4101Dictionary.tab_same
  · exact graph_exists (IU4101LookupBank.field_code (Num.const N₀)
      ((field_word_code (Num.const rank) (Num.const a) (Num.const len) (Num.const b) (Num.const data)).look
        (Num.norm (V.root M))))
  · exact graph_exists (fields_code (Num.const _) (Num.const _) (Num.const _) (Num.const _)
      (Num.const _) (Num.norm (V.root M)))
  · intro j hj
    change IU4101LookupBank.field N₀ (look (fieldWord rank a len b data) j) = _
    rw [field_read rank a len b data hj]
    unfold fields
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl

def edgeIndex (z i D : M.obj) (rank loRec upRec : N M) :=
  fieldWord rank (lo loRec) (lo (hi loRec)) (lo upRec)
    (hi (restrictRecord z i D (hi loRec) upRec))

def lowerTemplate (z i D : M.obj) (rank lowerOff loRec upRec : N M) :=
  fieldWord (constField rank) (variableField lowerOff) (constField (lo (hi loRec)))
    (constField (lo upRec)) (constField (hi (restrictRecord z i D (hi loRec) upRec)))

def upperTemplate (z i D : M.obj) (rank upperOff loRec upRec : N M) :=
  fieldWord (constField rank) (constField (lo loRec)) (constField (lo (hi loRec)))
    (variableField upperOff) (constField (hi (restrictRecord z i D (hi loRec) upRec)))

theorem lower_template_exact (z i D : M.obj) (N₀ rank off loRec upRec : N M) :
    IU4101LookupBank.index N₀ (lowerTemplate z i D rank off loRec upRec) =
      edgeIndex z i D rank (cp (plus N₀ off) (hi loRec)) upRec := by
  unfold lowerTemplate edgeIndex
  rw [render_fields]
  simp [IU4101LookupBank.field,constField,variableField,nz]

theorem upper_template_exact (z i D : M.obj) (N₀ rank off loRec upRec : N M) :
    IU4101LookupBank.index N₀ (upperTemplate z i D rank off loRec upRec) =
      edgeIndex z i D rank loRec (cp (plus N₀ off) (hi upRec)) := by
  unfold upperTemplate edgeIndex
  rw [render_fields]
  simp [IU4101LookupBank.field,constField,variableField,nz,restrictRecord]

end IU4101FirstSuccessorRestriction
