import IU4101FirstSuccessorRestriction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction 
open IU4101BottomWords IU4101BottomRecords IU4101LookupBank IU4101LookupSeparation Classical
noncomputable section
namespace IU4101FirstSuccessorPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def lowerRecord (w j : N M) := lo (look w j)
def lowerWord (w j : N M) := hi (lowerRecord w j)
def innerSize (u : N M) := stack (look u) (lo u)
def available (w j : N M) := innerSize (lowerWord w j)
def bound (w : N M) := stack (available w) (lo w)

theorem size_code {u : Γ → N M} (du : Num A u) : Num A (fun a => innerSize (u a)) := by
  have h := (du.lo.tab (show FnV A (fun t j => look (u t) j) from
    du.up.look (Num.norm (V.last A)))).hi
  simpa only [tab,hi_cp,innerSize] using h

theorem lower_name_bound {w j k : N M} (jh : j < lo w) (kh : k < lo (lowerWord w j)) :
    look (lowerWord w j) k ≤ bound w := by
  let jn := Num.norm (V.root M)
  have outer := stack_traces_bound (f:=available w)
    (graph_exists (size_code ((Num.const w).look jn).lo.hi)) jh
  have inner (u : N M) (k : N M) (h : k < lo u) : look u k ≤
      stack (fun q => look u q) (lo u) := by
    exact stack_traces_bound (f:=look u) (graph_exists ((Num.const u).look jn)) h
  exact ll (inner _ _ kh) outer

def markerIndex (j : N M) := S (cp 0 j)
def markerMain (w : N M) := tab (S (bound w)) markerIndex

theorem marker_index_inside (M : Model.{u}) : Inside (@markerIndex M) :=
  graph_exists (((Num.const 0).cp (Num.norm (V.root M))).s)

theorem marker_main_len (w : N M) : lo (markerMain w) = S (bound w) := lo_tab _ _

theorem marker_main_read (z i D : M.obj) {w j : N M} (jh : j ≤ bound w) :
    symbolAt z i D (look (markerMain w) j) = markerSymbol (nameAt z D j).v := by
  unfold markerMain
  rw [look_tab (marker_index_inside M) (ltS.mpr jh)]
  simp [markerIndex,symbolAt,sn,pred_s]

def blankCode (M : Model.{u}) : N M := tab 0 (fun _ => 0)
def candidate (w m : N M) := cp m (cp (markerMain w) (blankCode M))

theorem candidate_valid (z i D : M.obj) (w m : N M) : Valid z i D (candidate w m) := by
  unfold Valid candidate blankCode
  rw [hi_cp,hi_cp,lo_tab]
  intro j k jh
  exact (lt0 j jh).elim

theorem restricted_main_marker_distinguishes (z i D : M.obj) (w u v : N M)
    {q p : N M} (qh : q ≤ bound w) (pu : p < lo u) (pv : p < lo v)
    (qu : nameAt z D q = nameAt z D (look u p))
    (qv : nameAt z D q ≠ nameAt z D (look v p)) :
    restrictWord z i D u (markerMain w) ≠ restrictWord z i D v (markerMain w) := by
  intro eq
  have rq : q < lo (markerMain w) := by rw [marker_main_len]; exact ltS.mpr qh
  have f := congrArg (fun t => look t q) eq
  rw [restrict_word_read z i D u (markerMain w) rq,restrict_word_read z i D v (markerMain w) rq,
    marker_main_read z i D qh] at f
  have eqd := (vec_read z D (markerSymbol (nameAt z D q).v) pu).symm.trans
    ((congrArg (fun t => look t p) (cp_inj f).2).trans
      (vec_read z D (markerSymbol (nameAt z D q).v) pv))
  rw [digit_marker,digit_marker,ite_eq_left (congrArg Real.v qu),
    ite_eq_right (fun e => qv (Real.ext e))] at eqd
  exact nz eqd


theorem stages (M : Model.{u}) :
    (1 : N M) < S (1 : N M) ∧ S (1 : N M) < S (S (1 : N M)) ∧
    S (S (1 : N M)) < S (S (S (1 : N M))) ∧ S (S (S (1 : N M))) < fieldCount M :=
  ⟨next _,next _,next _,next _⟩

private theorem succ_eq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_is_succ (M : Model.{u}) : (1 : N M) = S 0 := rfl
attribute [local simp] sn succ_eq zero_ne_succ one_is_succ

theorem lower_header_separates (z i D : M.obj) (rank off a b up : N M)
    (h : lo a ≠ lo b) :
    DistinctWords (upperTemplate z i D rank off a up) (upperTemplate z i D rank off b up) := by
  obtain ⟨a1,a2,a3,a4⟩ := stages M
  have h1 := IU823FO.trans (IU823FO.trans a1 a2) (IU823FO.trans a3 a4)
  apply visible_offset_separates (i:=1)
  · simpa only [upperTemplate,fieldWord,lo_tab] using h1
  · simpa only [upperTemplate,fieldWord,lo_tab] using h1
  · unfold upperTemplate
    rw [field_read _ _ _ _ _ h1,field_read _ _ _ _ _ h1]
    simpa [fields,constField] using h

theorem lower_length_separates (z i D : M.obj) (rank off a b up : N M)
    (h : lo (hi a) ≠ lo (hi b)) :
    DistinctWords (upperTemplate z i D rank off a up) (upperTemplate z i D rank off b up) := by
  obtain ⟨_,a2,a3,a4⟩ := stages M
  have h2 := IU823FO.trans a2 (IU823FO.trans a3 a4)
  apply visible_offset_separates (i:=S (1 : N M))
  · simpa only [upperTemplate,fieldWord,lo_tab] using h2
  · simpa only [upperTemplate,fieldWord,lo_tab] using h2
  · unfold upperTemplate
    rw [field_read _ _ _ _ _ h2,field_read _ _ _ _ _ h2]
    simpa [fields,constField] using h

theorem lower_data_separates (z i D : M.obj) (rank off a b up : N M)
    (h : restrictWord z i D (hi a) (lo (hi up)) ≠ restrictWord z i D (hi b) (lo (hi up))) :
    DistinctWords (upperTemplate z i D rank off a up) (upperTemplate z i D rank off b up) := by
  obtain ⟨_,_,_,h4⟩ := stages M
  apply visible_offset_separates (i:=S (S (S (1 : N M))))
  · simpa only [upperTemplate,fieldWord,lo_tab] using h4
  · simpa only [upperTemplate,fieldWord,lo_tab] using h4
  · unfold upperTemplate
    rw [field_read _ _ _ _ _ h4,field_read _ _ _ _ _ h4]
    simp [fields,constField,restrictRecord]
    exact fun e => h (cp_inj e).1

theorem actual_lower_templates_separate {p K : M.obj} (raw : IU311Internal.Raw M p K)
    (z i D : M.obj) (rank off w m : N M) {j k : N M} (jh : j < lo w)
    (hne : outputAt p z D (lowerRecord w j) ≠ outputAt p z D (lowerRecord w k)) :
    DistinctWords (upperTemplate z i D rank off (lowerRecord w j) (candidate w m))
      (upperTemplate z i D rank off (lowerRecord w k) (candidate w m)) := by
  by_cases mEq : lo (lowerRecord w j) = lo (lowerRecord w k)
  · by_cases lenEq : lo (lowerWord w j) = lo (lowerWord w k)
    · have h : ¬ ∀ p : N M, p < lo (lowerWord w j) →
          (nameAt z D (look (lowerWord w j) p)).v =
            (nameAt z D (look (lowerWord w k) p)).v := by
        intro eq
        exact hne ((IU4101RawNameCircuit.payload_equal_exact raw z D _ _).mpr ⟨mEq,lenEq,eq⟩)
      obtain ⟨t,nt⟩ := Classical.not_forall.mp h
      have th : t < lo (lowerWord w j) := Classical.byContradiction (fun no => nt (fun ok => (no ok).elim))
      have uh : t < lo (lowerWord w k) := lenEq ▸ th
      have une : nameAt z D (look (lowerWord w j) t) ≠ nameAt z D (look (lowerWord w k) t) :=
        fun e => nt (fun _ => congrArg Real.v e)
      apply lower_data_separates
      simpa only [candidate,hi_cp,lo_cp,lowerWord] using
        restricted_main_marker_distinguishes z i D w (lowerWord w j) (lowerWord w k)
          (lower_name_bound jh th) th uh rfl une
    · exact lower_length_separates _ _ _ _ _ _ _ _ lenEq
  · exact lower_header_separates _ _ _ _ _ _ _ _ mEq

theorem upper_variable (z i D : M.obj) (rank off loRec upRec : N M) :
    Variable (upperTemplate z i D rank off loRec upRec) := by
  obtain ⟨_,_,h3,h4⟩ := stages M
  let j := S (S (1 : N M))
  have h : j < fieldCount M := IU823FO.trans h3 h4
  refine ⟨j,by simpa only [upperTemplate,fieldWord,lo_tab] using h,?_⟩
  unfold upperTemplate
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField,j]


theorem bound_code {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => bound (w t)) := by
  let c := Num.norm (V.last A)
  have q := (dw.lo.tab (show FnV A (fun t j => available (w t) j) from
    size_code (dw.up.look c).lo.hi)).hi
  simpa only [tab,hi_cp,bound] using q

theorem marker_main_code {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => markerMain (w t)) :=
  (bound_code dw).s.tab (FnV.fixed (marker_index_inside M))

theorem candidate_code {w m : Γ → N M} (dw : Num A w) (dm : Num A m) :
    Num A (fun t => candidate (w t) (m t)) :=
  dm.cp ((marker_main_code dw).cp (Num.const (blankCode M)))

theorem upper_template_code {z i D : Γ → M.obj} {rank off a b : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D)
    (dr : Num A rank) (doff : Num A off) (da : Num A a) (db : Num A b) :
    Num A (fun t => upperTemplate (z t) (i t) (D t) (rank t) (off t) (a t) (b t)) :=
  field_word_code ((Num.const 0).cp dr) ((Num.const 0).cp da.lo)
    ((Num.const 0).cp da.hi.lo) ((Num.const 1).cp doff)
    ((Num.const 0).cp (restrict_record_code dz di dd da.hi db).hi)

def demand (z i D : M.obj) (rank w : N M) :=
  tab (lo w) (fun j => cp (upperTemplate z i D rank 0 (lowerRecord w j) (candidate w 0)) (hi (look w j)))

theorem demand_read (z i D : M.obj) (rank w : N M) {j : N M} (jh : j < lo w) :
    look (demand z i D rank w) j =
      cp (upperTemplate z i D rank 0 (lowerRecord w j) (candidate w 0)) (hi (look w j)) := by
  let jn := Num.norm (V.root M)
  exact look_tab (a:=fun j => cp (upperTemplate z i D rank 0 (lowerRecord w j) (candidate w 0))
    (hi (look w j))) (graph_exists ((upper_template_code (V.const z) (V.const i) (V.const D)
      (Num.const rank) (Num.const 0) ((Num.const w).look jn).lo
      (Num.const (candidate w 0))).cp ((Num.const w).look jn).hi)) jh

/-- Genuine finite placement arm: one new legal ordinary rank-one
    vertex can realize arbitrary prescribed edges to any internally
    finite list of *distinct actual* bottom records. Its main word
    contains all the necessary singleton tests, and the same fixed
    lookup succeeds above every lower bound in any required partition.
    No assumed lawful template list or post-hoc index freeness. -/
theorem actual_place_first_successor_against_bottom (M : Model.{u}) :
    ∃ r : Real M, ∀ (z i D p K : M.obj) (rank w part lower : N M),
      IU311Internal.Raw M p K →
      (∀ j k : N M, j < lo w → k < lo w → j ≠ k →
        outputAt p z D (lowerRecord w j) ≠ outputAt p z D (lowerRecord w k)) →
      ∃ m : N M, lo m = part ∧ lower < m ∧
        Valid z i D (candidate w m) ∧
        ∀ j : N M, j < lo w →
          bit r (edgeIndex z i D rank (lowerRecord w j) (candidate w m)) =
            IU823FO.bool (hi (look w j)) := by
  obtain ⟨table,actual⟩ := actual_lookup_from_visible_distinctions M
  refine ⟨table,fun z i D p K rank w part lower raw diff => ?_⟩
  let d := demand z i D rank w
  have len : lo d = lo w := lo_tab _ _
  have read (j : N M) (jh : j < lo d) :
      pattern d j = upperTemplate z i D rank 0 (lowerRecord w j) (candidate w 0) := by
    unfold pattern
    rw [demand_read z i D rank w (len ▸ jh),lo_cp]
  have vars (j : N M) (jh : j < lo d) : Variable (pattern d j) := by
    rw [read j jh]
    exact upper_variable _ _ _ _ _ _ _
  have dt (j k : N M) (jh : j < lo d) (kh : k < lo d) (ne : j ≠ k) :
      DistinctWords (pattern d j) (pattern d k) := by
    rw [read j jh,read k kh]
    exact actual_lower_templates_separate raw z i D rank 0 w 0 (len ▸ jh) (diff j k (len ▸ jh) (len ▸ kh) ne)
  obtain ⟨m,mp,mh,r⟩ := actual d part lower vars dt
  refine ⟨m,mp,mh,candidate_valid z i D w m,fun j jh => ?_⟩
  have h := r j (len.symm ▸ jh)
  have ca : cp (plus m 0) (hi (candidate w 0)) = candidate w m := by simp [candidate]
  unfold address desired at h
  rw [read j (len.symm ▸ jh),upper_template_exact,ca,demand_read z i D rank w jh,hi_cp] at h
  exact h

end IU4101FirstSuccessorPlacement
