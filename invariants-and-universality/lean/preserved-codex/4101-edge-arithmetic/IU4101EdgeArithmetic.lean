import IU4101PackedEquality
import IU4101FirstSuccessorRestriction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101FirstSuccessorAlphabet
open IU4101BottomWords IU4101BottomRecords IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction
open IU4101FirstSuccessorObservation IU4101SymbolEqualityCircuit IU4101PackedEquality
open IU4101MaskEqualityCircuit IU4101DenseMixed IU4101DualSuccessorPlacement Classical
open IU4101SuccessorCircuit (t2)
noncomputable section
namespace IU4101EdgeArithmetic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 17000000
set_option maxRecDepth 9500

def names (T : M.obj) (a b : N M) :=
  hit T (markerName a) (markerName b)

def picked (T : M.obj) (a b : N M) :=
  if names T a b then (1 : N M) else 0

def seen (T U : M.obj) (p e : N M) : N M :=
  if kind p = 0 then 0
  else if kind p = 1 then picked T (arg p) e
  else if foundIn U (arg p) e then t2 M else 0

theorem names_code {T : Γ → M.obj} {a b : Γ → N M} (dt : V A T) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => names (T t) (a t) (b t)) :=
  hit_code dt ((Num.const 0).cp da).s ((Num.const 0).cp db).s

theorem seen_code {T U : Γ → M.obj} {p e : Γ → N M}
    (dt : V A T) (du : V A U) (dp : Num A p) (de : Num A e) :
    Num A (fun t => seen (T t) (U t) (p t) (e t)) :=
  let k := kind_code dp
  Num.cond (k.eq (Num.const 0)) (Num.const 0)
    (Num.cond (k.eq (Num.const 1))
      (Num.cond (names_code dt dp.pred.hi de) (Num.const 1) (Num.const 0))
      (Num.cond (found_in_code du dp.pred.hi de) (Num.const (t2 M)) (Num.const 0)))

theorem tag_exact (z s x : M.obj) (p : N M) : tag (symbolAt z s x p) = kind p := by
  unfold symbolAt kind
  by_cases e : p = 0
  · simp [e,tag_dummy]
  · by_cases d : lo (pred p) = 0
    · simp [e,d,tag_marker]
    · simp [e,d,tag_actual,t2]

theorem names_exact {T z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (a b : N M) :
    names T a b ↔ (nameAt z x a).v = (nameAt z x b).v :=
  (h _ _).trans (marker_eq _ _ _ _ _)

theorem picked_exact {T z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b) (a b : N M) :
    picked T a b = (if nameAt z x a = nameAt z x b then (1 : N M) else 0) := by
  unfold picked
  have eq : names T a b ↔ nameAt z x a = nameAt z x b :=
    (names_exact h a b).trans ⟨Real.ext,congrArg Real.v⟩
  rw [propext eq]

theorem seen_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (p e : N M) :
    seen T U p e = IU4101FirstSuccessorRestriction.digit (symbolAt z s x p) (nameAt z x e).v := by
  unfold seen kind symbolAt arg
  by_cases zero : p = 0
  · simp [zero,IU4101FirstSuccessorRestriction.digit,tag_dummy]
  · simp only [zero,ite_false]
    by_cases mk : lo (pred p) = 0
    · simp only [mk,ite_true,nz,ite_false,digit_marker]
      unfold picked
      rw [propext (names_exact h _ _)]
    · have ne0 : t2 M ≠ 0 := sn _
      have ne1 : t2 M ≠ 1 := (ne_of_lt (next (1 : N M))).symm
      simp only [mk,ite_false,ne0,ne1,digit_actual]
      rw [propext ((m _ _).trans (selected_letter_mem _ _ _ _).symm)]
      rfl

def oracleVec (T U : M.obj) (l p : N M) :=
  tab (lo l) (fun j => seen T U p (look l j))

def oracleRestriction (T U : M.obj) (l p : N M) :=
  cp (kind p) (oracleVec T U l p)

theorem oracle_restriction_code {T U : Γ → M.obj} {l p : Γ → N M}
    (dt : V A T) (du : V A U) (dl : Num A l) (dp : Num A p) :
    Num A (fun t => oracleRestriction (T t) (U t) (l t) (p t)) :=
  (kind_code dp).cp (dl.lo.tab (show FnV A (fun t j => seen (T t) (U t) (p t) (look (l t) j)) from
    seen_code dt.up du.up dp.up (dl.up.look (Num.norm (V.last A)))))

theorem oracle_restriction_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (l p : N M) :
    oracleRestriction T U l p = restriction z x (symbolAt z s x p) l := by
  unfold oracleRestriction oracleVec restriction vec
  rw [tag_exact]
  apply congrArg (cp (kind p))
  exact congrArg (tab (lo l)) (funext (fun j => seen_exact h m p (look l j)))

def oracleWord (T U : M.obj) (l v : N M) :=
  tab (lo v) (fun j => oracleRestriction T U l (look v j))

theorem oracle_word_code {T U : Γ → M.obj} {l v : Γ → N M}
    (dt : V A T) (du : V A U) (dl : Num A l) (dv : Num A v) :
    Num A (fun t => oracleWord (T t) (U t) (l t) (v t)) :=
  dv.lo.tab (show FnV A (fun t j => oracleRestriction (T t) (U t) (l t) (look (v t) j)) from
    oracle_restriction_code dt.up du.up dl.up (dv.up.look (Num.norm (V.last A))))

theorem oracle_word_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (l v : N M) :
    oracleWord T U l v = restrictWord z s x l v := by
  unfold oracleWord restrictWord
  exact congrArg (tab (lo v)) (funext (fun j => oracle_restriction_exact h m l (look v j)))

def oraclePlaces (T : M.obj) (l k : N M) :=
  tab (lo l) (fun j => picked T k (look l j))

theorem oracle_places_code {T : Γ → M.obj} {l k : Γ → N M}
    (dt : V A T) (dl : Num A l) (dk : Num A k) :
    Num A (fun t => oraclePlaces (T t) (l t) (k t)) :=
  dl.lo.tab (show FnV A (fun t j => picked (T t) (k t) (look (l t) j)) from
    Num.cond (names_code dt.up dk.up (dl.up.look (Num.norm (V.last A)))) (Num.const 1) (Num.const 0))

def oracleVisible (T : M.obj) (l w j : N M) :=
  ∃ k : N M, k < lo l ∧ names T (look l k) (lo (look w j))

theorem oracle_visible_code {T : Γ → M.obj} {l w j : Γ → N M}
    (dt : V A T) (dl : Num A l) (dw : Num A w) (dj : Num A j) :
    IU823FO.D A (fun t => oracleVisible (T t) (l t) (w t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt dl.up.lo).and (names_code dt.up (dl.up.look k) (dw.up.look dj.up).lo)

theorem oracle_visible_exact {T z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (l w j : N M) (jh : j < lo w) :
    oracleVisible T l w j ↔ keyVisible (tripleWord z s x w) (wordAt z x l) (lo l) j := by
  unfold oracleVisible keyVisible
  apply exists_congr
  intro k
  apply and_congr_right
  intro kh
  rw [(word_at_is_word z x l).2 _ kh,(triple_word_spec z s x w).2 _ jh,asN_v,asN_v,key_at]
  exact names_exact h _ _

def oracleStep (T : M.obj) (l w j acc : N M) :=
  if oracleVisible T l w j then IU4101SingleMatching.appendPair acc j 0 else acc

theorem oracle_step_code {T : Γ → M.obj} {l w j acc : Γ → N M}
    (dt : V A T) (dl : Num A l) (dw : Num A w) (dj : Num A j) (da : Num A acc) :
    Num A (fun t => oracleStep (T t) (l t) (w t) (j t) (acc t)) :=
  Num.cond (oracle_visible_code dt dl dw dj) (IU4101SingleMatching.append_code da dj (Num.const 0)) da

def oracleTrace (T : M.obj) (l w : N M) := iter 0 (oracleStep T l w) (lo w)

theorem oracle_trace_code {T : Γ → M.obj} {l w : Γ → N M}
    (dt : V A T) (dl : Num A l) (dw : Num A w) :
    Num A (fun t => oracleTrace (T t) (l t) (w t)) :=
  (Num.const 0).iter dw.lo (oracle_step_code dt.up.up dl.up.up dw.up.up
    (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem oracle_trace_exact {T z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b) (l w : N M) :
    oracleTrace T l w = trace z s x l w := by
  let base := base M
  let step := oracleStep T l w
  let target := retainStep (tripleWord z s x w) (wordAt z x l) (lo l)
  have od : Step step :=
    fun a b => oracle_step_code (V.const T) (Num.const l) (Num.const w) a b
  have td : Step target :=
    fun a b => retain_step_code (V.const _) (V.const _) (Num.const _) a b
  apply IU823FO.D.ind (r:=fun r => r ≤ lo w → iter 0 step r = iter 0 target r) _ _ _ (lo w) (.inl rfl)
  · let r := Num.norm (V.root M)
    exact (r.le (Num.const (lo w))).imp
      ((Num.iter (s:=fun _ => step) (Num.const 0) r
        (od (Num.norm (V.last base)).up (Num.norm (V.last base.up)))).eq
       (Num.iter (s:=fun _ => target) (Num.const 0) r
        (td (Num.norm (V.last base)).up (Num.norm (V.last base.up)))))
  · intro _
    rw [iter_zero _ od,iter_zero _ td]
  · intro n ih bound
    have nw := tll (next n) bound
    rw [iter_succ _ od,iter_succ _ td,ih (le_of_lt nw)]
    unfold step target oracleStep retainStep
    rw [propext (oracle_visible_exact h l w n nw)]

def oracleTriple (T U : M.obj) (l k : N M) :=
  cp (oraclePlaces T l (lo k)) (cp (lo (hi k)) (oracleWord T U l (hi (hi k))))

theorem oracle_triple_code {T U : Γ → M.obj} {l k : Γ → N M}
    (dt : V A T) (du : V A U) (dl : Num A l) (dk : Num A k) :
    Num A (fun t => oracleTriple (T t) (U t) (l t) (k t)) :=
  (oracle_places_code dt dl dk.lo).cp (dk.hi.lo.cp (oracle_word_code dt du dl dk.hi.hi))

theorem oracle_triple_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (l k : N M) :
    oracleTriple T U l k = restrTriple z s x l k := by
  unfold oracleTriple restrTriple oraclePlaces keyPlaces
  rw [oracle_word_exact h m]
  exact congrArg (fun a => cp a _) (congrArg (tab (lo l)) (funext fun j => picked_exact h _ _))

def oracleTriples (T U : M.obj) (l w : N M) :=
  let t := oracleTrace T l w
  tab (lo t) (fun j => oracleTriple T U l (look w (lo (look t j))))

theorem oracle_triples_code {T U : Γ → M.obj} {l w : Γ → N M}
    (dt : V A T) (du : V A U) (dl : Num A l) (dw : Num A w) :
    Num A (fun t => oracleTriples (T t) (U t) (l t) (w t)) :=
  let s := oracle_trace_code dt dl dw
  s.lo.tab (show FnV A (fun t j => oracleTriple (T t) (U t) (l t)
    (look (w t) (lo (look (oracleTrace (T t) (l t) (w t)) j)))) from
    oracle_triple_code dt.up du.up dl.up (dw.up.look ((s.up.look (Num.norm (V.last A))).lo)))

theorem oracle_triples_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (l w : N M) :
    oracleTriples T U l w = restrictedTriples z s x l w := by
  unfold oracleTriples restrictedTriples
  rw [oracle_trace_exact h]
  exact congrArg (tab _) (funext (fun j => oracle_triple_exact h m l _))

def oracleAddress (T U : M.obj) (rank a b : N M) :=
  fieldWord rank (lo a) (lo (hi a)) (lo b)
    (cp (oracleWord T U (hi a) (lo (hi b))) (oracleTriples T U (hi a) (hi (hi b))))

theorem oracle_address_code {T U : Γ → M.obj} {r a b : Γ → N M}
    (dt : V A T) (du : V A U) (dr : Num A r) (da : Num A a) (db : Num A b) :
    Num A (fun t => oracleAddress (T t) (U t) (r t) (a t) (b t)) :=
  field_word_code dr da.lo da.hi.lo db.lo
    ((oracle_word_code dt du da.hi db.hi.lo).cp (oracle_triples_code dt du da.hi db.hi.hi))

/-- Every actual table index, including complete ordered restricted triples
    and retained key positions, is purely numerical in the uniform
    semantic symbol-equality and membership gate answers. -/
theorem oracle_address_exact {T U z s x : M.obj}
    (h : ∀ a b : N M, hit T a b ↔ symbolAt z s x a = symbolAt z s x b)
    (m : ∀ a b : N M, foundIn U a b ↔ Holds z x (read M (read M x s) a.v) (nameAt z x b).v)
    (rank a b : N M) :
    oracleAddress T U rank a b = edgeIndex z s x rank a b := by
  unfold oracleAddress edgeIndex restrictRecord
  rw [hi_cp,oracle_word_exact h m,oracle_triples_exact h m]

def QueriesAgree (T U T' U' : M.obj) (n : N M) :=
  ∀ i j : N M, i < n → j < n → (names T i j ↔ names T' i j) ∧ (foundIn U i j ↔ foundIn U' i j)

private theorem arg_bound (i : N M) : arg i ≤ i := by
  unfold arg
  have h : pred i ≤ i := by
    rcases casesN i with rfl|⟨j,rfl⟩
    · rw [pred0]
      exact .inl rfl
    · rw [pred_s]
      exact le_of_lt (next _)
  exact ll (hi_le_self _) h

theorem visible_congr {T U T' U' : M.obj} {n l w : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (wn : w < n) (j : N M) :
    oracleVisible T l w j ↔ oracleVisible T' l w j := by
  unfold oracleVisible
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  exact (agree _ _ (llt (look_le_self _ _) ln)
    (llt (ll (lo_le_self _) (look_le_self _ _)) wn)).1

theorem trace_congr {T U T' U' : M.obj} {n l w : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (wn : w < n) : oracleTrace T l w = oracleTrace T' l w := by
  unfold oracleTrace
  apply IU823FO.D.ind (r:=fun r => iter 0 (oracleStep T l w) r = iter 0 (oracleStep T' l w) r) _ _ _ (lo w)
  · let base := base M
    let r := Num.norm (V.root M)
    let p := (Num.const 0).iter (s:=fun _ => oracleStep T l w) r
      (oracle_step_code (V.const T) (Num.const l) (Num.const w)
        (Num.norm (V.last base)).up (Num.norm (V.last base.up)))
    let q := (Num.const 0).iter (s:=fun _ => oracleStep T' l w) r
      (oracle_step_code (V.const T') (Num.const l) (Num.const w)
        (Num.norm (V.last base)).up (Num.norm (V.last base.up)))
    exact p.eq q
  · rw [iter_zero _ (fun a b => oracle_step_code (V.const T) (Num.const l) (Num.const w) a b),
      iter_zero _ (fun a b => oracle_step_code (V.const T') (Num.const l) (Num.const w) a b)]
  · intro j ih
    rw [iter_succ _ (fun a b => oracle_step_code (V.const T) (Num.const l) (Num.const w) a b),
      iter_succ _ (fun a b => oracle_step_code (V.const T') (Num.const l) (Num.const w) a b),ih]
    unfold oracleStep
    rw [propext (visible_congr agree ln wn j)]

theorem restriction_congr {T U T' U' : M.obj} {n l p : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (pn : p < n) :
    oracleRestriction T U l p = oracleRestriction T' U' l p := by
  unfold oracleRestriction oracleVec
  apply congrArg (cp (kind p))
  apply congrArg (tab (lo l))
  funext j
  have b := agree (arg p) (look l j) (llt (arg_bound p) pn) (llt (look_le_self _ _) ln)
  unfold seen picked
  rw [propext b.1,propext b.2]

theorem word_congr {T U T' U' : M.obj} {n l v : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (vn : v < n) :
    oracleWord T U l v = oracleWord T' U' l v := by
  unfold oracleWord
  exact congrArg (tab (lo v)) (funext fun j => restriction_congr agree ln (llt (look_le_self _ _) vn))

theorem places_congr {T U T' U' : M.obj} {n l k : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (kn : k < n) : oraclePlaces T l k = oraclePlaces T' l k := by
  unfold oraclePlaces
  apply congrArg (tab (lo l))
  funext j
  unfold picked
  rw [propext (agree k (look l j) kn (llt (look_le_self _ _) ln)).1]

theorem triple_congr {T U T' U' : M.obj} {n l k : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (kn : k < n) :
    oracleTriple T U l k = oracleTriple T' U' l k := by
  unfold oracleTriple
  rw [places_congr agree ln (llt (lo_le_self _) kn),
    word_congr agree ln (llt (ll (hi_le_self _) (hi_le_self _)) kn)]

theorem triples_congr {T U T' U' : M.obj} {n l w : N M} (agree : QueriesAgree T U T' U' n)
    (ln : l < n) (wn : w < n) :
    oracleTriples T U l w = oracleTriples T' U' l w := by
  unfold oracleTriples
  rw [trace_congr agree ln wn]
  exact congrArg (tab _) (funext fun j => triple_congr agree ln (llt (look_le_self _ _) wn))

/-- Only the actual joint bounded name and membership rectangle is needed
    for the numerical table address of these concrete finite records.
    This is a finite bound in the model's own natural numbers. -/
theorem address_congr {T U T' U' : M.obj} {n a b : N M} (agree : QueriesAgree T U T' U' n)
    (an : a < n) (bn : b < n) (rank : N M) :
    oracleAddress T U rank a b = oracleAddress T' U' rank a b := by
  unfold oracleAddress
  have l := llt (hi_le_self a) an
  rw [word_congr agree l (llt (ll (lo_le_self _) (hi_le_self _)) bn),
    triples_congr agree l (llt (ll (hi_le_self _) (hi_le_self _)) bn)]

open IU4101SuccessorCircuit (found t4 t5)

def reply (w i j : N M) := look w (cp i j) = 1

def numericalNames (n w : N M) :=
  IU311Internal.cut M M.omega (fun g => ∃ i j : N M, i < n ∧ j < n ∧
    g = (symbolEq (markerName i) (markerName j)).v ∧ reply w i j)

def numericalMembers (n w : N M) :=
  IU311Internal.cut M M.omega (fun g => ∃ i j : N M, i < n ∧ j < n ∧ g = (found i j).v ∧ reply w i j)

private theorem reply_code {w i j : Γ → N M} (dw : Num A w) (di : Num A i) (dj : Num A j) :
    IU823FO.D A (fun t => reply (w t) (i t) (j t)) :=
  (dw.look (di.cp dj)).eq (Num.const 1)

private theorem name_gate_code {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun t => symbolEq (markerName (i t)) (markerName (j t))) :=
  (Num.const (t4 M)).cp (((Num.const 0).cp di).s.cp ((Num.const 0).cp dj).s)

private theorem found_gate_code {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun t => found (i t) (j t)) :=
  (Num.const (t5 M)).cp (di.cp dj)

private theorem n_names_code {g : Γ → M.obj} {n w : Γ → N M}
    (dg : V A g) (dn : Num A n) (dw : Num A w) :
    IU823FO.D A (fun t => ∃ i j : N M, i < n t ∧ j < n t ∧
      g t = (symbolEq (markerName i) (markerName j)).v ∧ reply (w t) i j) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (i.lt dn.up.up).and ((j.lt dn.up.up).and
    ((dg.up.up.eq (name_gate_code i j).v).and (reply_code dw.up.up i j)))

private theorem n_members_code {g : Γ → M.obj} {n w : Γ → N M}
    (dg : V A g) (dn : Num A n) (dw : Num A w) :
    IU823FO.D A (fun t => ∃ i j : N M, i < n t ∧ j < n t ∧
      g t = (found i j).v ∧ reply (w t) i j) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (i.lt dn.up.up).and ((j.lt dn.up.up).and
    ((dg.up.up.eq (found_gate_code i j).v).and (reply_code dw.up.up i j)))

theorem numerical_names_code {n w : Γ → N M} (dn : Num A n) (dw : Num A w) :
    V A (fun t => numericalNames (n t) (w t)) :=
  IU311Internal.vCut (V.const _) (n_names_code (V.last A) dn.up dw.up)

theorem numerical_members_code {n w : Γ → N M} (dn : Num A n) (dw : Num A w) :
    V A (fun t => numericalMembers (n t) (w t)) :=
  IU311Internal.vCut (V.const _) (n_members_code (V.last A) dn.up dw.up)

theorem numerical_names_read (n w i j : N M) (ih : i < n) (jh : j < n) :
    names (numericalNames n w) i j ↔ reply w i j := by
  unfold names hit numericalNames
  rw [IU311Internal.mem_cut _
    (n_names_code (V.root M) (Num.const n) (Num.const w)),
      and_iff_right (symbolEq (markerName i) (markerName j)).ok]
  constructor
  · rintro ⟨a,b,_,_,e,v⟩
    have e := (cp_inj (N.ext e)).2
    obtain ⟨a',b'⟩ := cp_inj e
    have e₁ := (cp_inj (injS a')).2
    have e₂ := (cp_inj (injS b')).2
    exact e₂.symm ▸ e₁.symm ▸ v
  · intro v
    exact ⟨i,j,ih,jh,rfl,v⟩

theorem numerical_members_read (n w i j : N M) (ih : i < n) (jh : j < n) :
    foundIn (numericalMembers n w) i j ↔ reply w i j := by
  unfold foundIn numericalMembers
  rw [IU311Internal.mem_cut _
    (n_members_code (V.root M) (Num.const n) (Num.const w)),
      and_iff_right (found i j).ok]
  constructor
  · rintro ⟨a,b,_,_,e,v⟩
    obtain ⟨e₁,e₂⟩ := cp_inj ((cp_inj (N.ext e)).2)
    exact e₂.symm ▸ e₁.symm ▸ v
  · intro v
    exact ⟨i,j,ih,jh,rfl,v⟩

def sampleNames (T : M.obj) (n : N M) :=
  tab (S (cp n n)) (fun g => if names T (lo g) (hi g) then 1 else 0)

def sampleMembers (U : M.obj) (n : N M) :=
  tab (S (cp n n)) (fun g => if foundIn U (lo g) (hi g) then 1 else 0)

private theorem pair_inside {i j n : N M} (iN : i < n) (jN : j < n) :
    cp i j < S (cp n n) :=
  IU823FO.trans (cp_lt (tll (strictR _ jN) (monoL _ (le_of_lt iN)))) (next _)

theorem sample_names_read (T : M.obj) (n i j : N M) (ih : i < n) (jh : j < n) :
    reply (sampleNames T n) i j ↔ names T i j := by
  unfold reply sampleNames
  have in' : Inside (fun g => if names T (lo g) (hi g) then 1 else 0) := by
    let g := Num.norm (V.root M)
    exact graph_exists (Num.cond (names_code (V.const T) g.lo g.hi) (Num.const 1) (Num.const 0))
  rw [look_tab in' (pair_inside ih jh),lo_cp,hi_cp]
  by_cases h : names T i j <;> simp [h,nz.symm]

theorem sample_members_read (U : M.obj) (n i j : N M) (ih : i < n) (jh : j < n) :
    reply (sampleMembers U n) i j ↔ foundIn U i j := by
  unfold reply sampleMembers
  have in' : Inside (fun g => if foundIn U (lo g) (hi g) then 1 else 0) := by
    let g := Num.norm (V.root M)
    exact graph_exists (Num.cond (found_in_code (V.const U) g.lo g.hi) (Num.const 1) (Num.const 0))
  rw [look_tab in' (pair_inside ih jh),lo_cp,hi_cp]
  by_cases h : foundIn U i j <;> simp [h,nz.symm]

/-- An exact finite transcript of the genuinely needed two Borel query
    families is equivalent to the complete numerical edge observation.
    The countable search is over numerical transcript codes only. -/
theorem address_transcript (T U : M.obj) (table : Real M) (rank a b : N M) :
    let n := S (cp a b)
    bit table (oracleAddress T U rank a b) = 1 ↔
      ∃ v w : N M,
        (∀ i j : N M, i < n → j < n →
          (reply v i j ↔ names T i j) ∧ (reply w i j ↔ foundIn U i j)) ∧
        bit table (oracleAddress (numericalNames n v) (numericalMembers n w) rank a b) = 1 := by
  let n := S (cp a b)
  have an : a < n := llt (cpL a b) (next _)
  have bn : b < n := llt (cpR a b) (next _)
  have same (v w : N M) (e : ∀ i j : N M, i < n → j < n →
      (reply v i j ↔ names T i j) ∧ (reply w i j ↔ foundIn U i j)) :
      QueriesAgree T U (numericalNames n v) (numericalMembers n w) n :=
    fun i j ih jh => ⟨((e i j ih jh).1.symm).trans (numerical_names_read n v i j ih jh).symm,
      ((e i j ih jh).2.symm).trans (numerical_members_read n w i j ih jh).symm⟩
  constructor
  · intro yes
    let v := sampleNames T n
    let w := sampleMembers U n
    have h (i j : N M) (ih : i < n) (jh : j < n) :
        (reply v i j ↔ names T i j) ∧ (reply w i j ↔ foundIn U i j) :=
      ⟨sample_names_read T n i j ih jh,sample_members_read U n i j ih jh⟩
    exact ⟨v,w,h,address_congr (same v w h) an bn rank ▸ yes⟩
  · rintro ⟨v,w,h,b⟩
    exact (address_congr (same v w h) an bn rank).symm ▸ b

end IU4101EdgeArithmetic
