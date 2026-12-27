import IU4101MixedLookup
import IU4101FirstSuccessorPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101FirstSuccessorRecords IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRestriction IU4101DualSuccessorPlacement IU4101LookupBank IU4101LookupSeparation
open IU4101BottomRecords IU4101MiddleLabel IU4101ThirdTopPlacement IU4101ThirdRestriction
open IU4101ThirdRecords IU4101ThirdRecordVisibility IU4101MixedLookup Classical
open IU4101FirstSuccessorPlacement (lowerRecord lowerWord markerMain markerIndex innerSize lower_name_bound
  marker_main_len marker_index_inside lower_length_separates lower_header_separates lower_data_separates
  upper_variable upper_template_code stages)
open IU4101DenseMixed (pair_split)
noncomputable section
namespace IU4101MiddlePlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5500000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def middleCandidate (n m : N M) := cp m (cp (prefixWord n) 0)

theorem middle_candidate_word (n m : N M) : middleWord (middleCandidate n m) = prefixWord n := by
  simp [middleWord,middleCandidate,rest,main,lo_zero,front_zero]

theorem middle_candidate_label_tail (n m : N M) :
    hi (label (middleCandidate n m)) = hi (label (middleCandidate n 0)) := by
  simp [label,stamps,triple,middleCandidate,rest,main,lo_zero]

theorem middle_candidate_valid (z i D : M.obj) (n m : N M) : Valid z i D (middleCandidate n m) := by
  unfold Valid KeyDistinct middleCandidate
  simp only [hi_cp,lo_zero]
  exact fun k _ h => (lt0 k h).elim

theorem mark_bound (w : N M) {a k : N M} (aH : a < lo w) (kH : k < lo (lowerWord w a)) :
    IU4101FirstSuccessorPlacement.markerIndex (look (lowerWord w a) k) ≤ innerSize (markerMain w) := by
  let q := look (lowerWord w a) k
  have qH : q < lo (markerMain w) := by rw [marker_main_len]; exact ltS.mpr (lower_name_bound aH kH)
  have h := stack_traces_bound (f:=look (markerMain w))
    (graph_exists ((Num.const (markerMain w)).look (Num.norm (V.root M)))) qH
  have e : look (markerMain w) q = IU4101FirstSuccessorPlacement.markerIndex q :=
    look_tab (marker_index_inside M) (ltS.mpr (lower_name_bound aH kH))
  rwa [e] at h

theorem bottom_templates (z i D : M.obj) {p K : M.obj} (raw : IU311Internal.Raw M p K)
    (rank w n : N M) (vis : innerSize (markerMain w) < n) {a b : N M} (ah : a < lo w)
    (ne : outputAt p z D (lowerRecord w a) ≠ outputAt p z D (lowerRecord w b)) :
    DistinctWords (upperTemplate z i D rank 0 (lowerRecord w a) (middleCandidate n 0))
      (upperTemplate z i D rank 0 (lowerRecord w b) (middleCandidate n 0)) := by
  by_cases mEq : lo (lowerRecord w a) = lo (lowerRecord w b)
  · by_cases lEq : lo (lowerWord w a) = lo (lowerWord w b)
    · have no : ¬ ∀ k : N M, k < lo (lowerWord w a) →
          (nameAt z D (look (lowerWord w a) k)).v = (nameAt z D (look (lowerWord w b) k)).v := by
        intro yes
        exact ne ((IU4101RawNameCircuit.payload_equal_exact raw z D _ _).mpr ⟨mEq,lEq,yes⟩)
      obtain ⟨k,no⟩ := Classical.not_forall.mp no
      have ka : k < lo (lowerWord w a) := Classical.byContradiction (fun e => no (fun yes => (e yes).elim))
      have kb : k < lo (lowerWord w b) := lEq ▸ ka
      have neq : (nameAt z D (look (lowerWord w a) k)).v ≠
          (nameAt z D (look (lowerWord w b) k)).v := fun q => no (fun _ => q)
      apply lower_data_separates
      intro h
      simp only [middleCandidate,hi_cp,lo_cp] at h
      let q := look (lowerWord w a) k
      let a₀ := IU4101FirstSuccessorPlacement.markerIndex q
      have an : a₀ < n := llt (mark_bound w ah ka) vis
      have ap : a₀ < lo (prefixWord n) := by simpa only [prefixWord,lo_tab] using an
      have t := congrArg (fun w => look w a₀) h
      rw [restrict_word_read z i D _ _ ap,restrict_word_read z i D _ _ ap,prefix_read an] at t
      have e : symbolAt z i D a₀ = markerSymbol (nameAt z D q).v := by
        simp [a₀,IU4101FirstSuccessorPlacement.markerIndex,symbolAt,sn,pred_s]
      rw [e] at t
      have p := (cp_inj t).2
      have f := congrArg (fun a => look a k) p
      change look (vec z D (markerSymbol (nameAt z D q).v) (lowerWord w a)) k =
        look (vec z D (markerSymbol (nameAt z D q).v) (lowerWord w b)) k at f
      rw [vec_read z D _ ka,vec_read z D _ kb,digit_marker,digit_marker,ite_eq_left rfl,
        ite_eq_right neq] at f
      exact nz f
    · exact lower_length_separates _ _ _ _ _ _ _ _ lEq
  · exact lower_header_separates _ _ _ _ _ _ _ _ mEq

def useUpper (w k : N M) := lo (look w k)

def topTemplate (z i j D : M.obj) (rank n t : N M) :=
  fieldWord (constField rank) (variableField 0) (constField (hi (label (middleCandidate n 0))))
    (constField (lo t)) (constField (hi (restrictRecord2 z i j D (prefixWord n) t)))

theorem top_template_code {z i j D : Γ → M.obj} {rank n t : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D)
    (dr : Num A rank) (dn : Num A n) (dt : Num A t) :
    Num A (fun x => topTemplate (z x) (i x) (j x) (D x) (rank x) (n x) (t x)) := by
  have p : Num A (fun t => prefixWord (n t)) := dn.tab (Num.norm (V.last A))
  let m := (Num.const 0).cp (p.cp (Num.const 0))
  exact field_word_code ((Num.const 0).cp dr) (Num.const (variableField 0))
    ((Num.const 0).cp (label_code m).hi) ((Num.const 0).cp dt.lo)
    ((Num.const 0).cp (restrict_record2_code dz di dj dd p dt).hi)

theorem top_template_eval (z i j D : M.obj) (N₀ rank n t : N M) :
    index N₀ (topTemplate z i j D rank n t) = edgeIndex2 z i j D rank (middleCandidate n N₀) t := by
  unfold topTemplate edgeIndex2
  rw [render_fields,middle_candidate_word,middle_candidate_label_tail n N₀]
  simp [field,constField,variableField,nz,middleCandidate]

private theorem succ_eq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_is_succ (M : Model.{u}) : (1 : N M) = S 0 := rfl
attribute [local simp] sn succ_eq zero_ne_succ one_is_succ

theorem top_template_var (z i j D : M.obj) (rank n t : N M) :
    Variable (topTemplate z i j D rank n t) := by
  obtain ⟨a,b,c,d⟩ := stages M
  have h := IU823FO.trans (IU823FO.trans a b) (IU823FO.trans c d)
  refine ⟨1,by simpa only [topTemplate,fieldWord,lo_tab] using h,?_⟩
  unfold topTemplate
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField]

theorem top_templates (z i j D : M.obj) (rank n r s : N M)
    (split : restrictRecord2 z i j D (prefixWord n) r ≠ restrictRecord2 z i j D (prefixWord n) s) :
    DistinctWords (topTemplate z i j D rank n r) (topTemplate z i j D rank n s) := by
  obtain ⟨_,_,c,d⟩ := stages M
  by_cases e : lo r = lo s
  · apply visible_offset_separates (i:=S (S (S (1 : N M))))
    · simpa only [topTemplate,fieldWord,lo_tab] using d
    · simpa only [topTemplate,fieldWord,lo_tab] using d
    · unfold topTemplate
      rw [field_read _ _ _ _ _ d,field_read _ _ _ _ _ d]
      have h : hi (restrictRecord2 z i j D (prefixWord n) r) ≠ hi (restrictRecord2 z i j D (prefixWord n) s) := by
        intro q
        let u := restrictRecord2 z i j D (prefixWord n) r
        let v := restrictRecord2 z i j D (prefixWord n) s
        have ll : lo u = lo v := by simpa only [u,v,restrictRecord2,lo_cp] using e
        exact split (calc
          u = cp (lo u) (hi u) := (pair_split _).symm
          _ = cp (lo v) (hi v) := by rw [ll,q]
          _ = v := pair_split _)
      simpa [fields,constField] using h
  · have h := IU823FO.trans c d
    apply visible_offset_separates (i:=S (S (1 : N M)))
    · simpa only [topTemplate,fieldWord,lo_tab] using h
    · simpa only [topTemplate,fieldWord,lo_tab] using h
    · unfold topTemplate
      rw [field_read _ _ _ _ _ h,field_read _ _ _ _ _ h]
      simpa [fields,constField] using e

theorem sectors_distinct (z i j D : M.obj) {rank1 rank2 : N M} (ne : rank1 ≠ rank2) (a n b : N M) :
    DistinctWords (upperTemplate z i D rank1 0 a (middleCandidate n 0)) (topTemplate z i j D rank2 n b) := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := stages M
  have h : (0 : N M) < fieldCount M := IU823FO.trans (next 0)
    (IU823FO.trans (IU823FO.trans a₁ a₂) (IU823FO.trans a₃ a₄))
  apply visible_offset_separates (i:=0)
  · simpa only [upperTemplate,fieldWord,lo_tab] using h
  · simpa only [topTemplate,fieldWord,lo_tab] using h
  · unfold upperTemplate topTemplate
    rw [field_read _ _ _ _ _ h,field_read _ _ _ _ _ h]
    simpa [fields,constField] using ne

def bottomDemand (z i D : M.obj) (rank w n : N M) :=
  tab (lo w) (fun k => cp (upperTemplate z i D rank 0 (lowerRecord w k) (middleCandidate n 0))
    (hi (look w k)))
def topDemand (z i j D : M.obj) (rank w n : N M) :=
  tab (lo w) (fun k => cp (topTemplate z i j D rank n (useUpper w k)) (hi (look w k)))

theorem bottom_demand_read (z i D : M.obj) (rank w n : N M) {k : N M} (h : k < lo w) :
    look (bottomDemand z i D rank w n) k =
      cp (upperTemplate z i D rank 0 (lowerRecord w k) (middleCandidate n 0)) (hi (look w k)) := by
  let d := (Num.const w).look (Num.norm (V.root M))
  exact look_tab (a:=fun k => cp (upperTemplate z i D rank 0 (lowerRecord w k) (middleCandidate n 0))
    (hi (look w k))) (graph_exists ((upper_template_code (V.const z) (V.const i) (V.const D)
      (Num.const rank) (Num.const 0) d.lo (Num.const (middleCandidate n 0))).cp d.hi)) h

theorem top_demand_read (z i j D : M.obj) (rank w n : N M) {k : N M} (h : k < lo w) :
    look (topDemand z i j D rank w n) k =
      cp (topTemplate z i j D rank n (useUpper w k)) (hi (look w k)) := by
  let d := (Num.const w).look (Num.norm (V.root M))
  exact look_tab (a:=fun k => cp (topTemplate z i j D rank n (useUpper w k)) (hi (look w k)))
    (graph_exists ((top_template_code (V.const z) (V.const i) (V.const j) (V.const D)
      (Num.const rank) (Num.const n) d.lo).cp d.hi)) h

/-- Genuine middle-vertex move at the original first two successors:
    with one common fresh label simultaneously meet all requests below
    and above. Both finite separators and the cross-sort noncollision
    are constructed on the actual printed records. -/
theorem actual_mixed_middle_extension (z i j D : M.obj) {p K : M.obj}
    (raw : IU311Internal.Raw M p K) (table : Real M) (lookup : UniformLookup table)
    (rank1 rank2 w₀ w₂ part bound : N M) (sectors : rank1 ≠ rank2)
    (low_diff : ∀ a b : N M, a < lo w₀ → b < lo w₀ → a ≠ b →
      outputAt p z D (lowerRecord w₀ a) ≠ outputAt p z D (lowerRecord w₀ b))
    (high_diff : ∀ a b : N M, a < lo w₂ → b < lo w₂ → a ≠ b →
      packed2 z i j D (useUpper w₂ a) ≠ packed2 z i j D (useUpper w₂ b)) :
    ∃ n m : N M, lo m = part ∧ bound < m ∧ Valid z i D (middleCandidate n m) ∧
      (∀ k : N M, k < lo w₀ →
        bit table (edgeIndex z i D rank1 (lowerRecord w₀ k) (middleCandidate n m)) =
          IU823FO.bool (hi (look w₀ k))) ∧
      ∀ k : N M, k < lo w₂ →
        bit table (edgeIndex2 z i j D rank2 (middleCandidate n m) (useUpper w₂ k)) =
          IU823FO.bool (hi (look w₂ k)) := by
  let B := cp w₂ (innerSize (markerMain w₀))
  obtain ⟨n,bn,visible⟩ := actual_bounded_record2_separation z i j D B
  let u := bottomDemand z i D rank1 w₀ n
  let v := topDemand z i j D rank2 w₂ n
  have ul : lo u = lo w₀ := lo_tab _ _
  have vl : lo v = lo w₂ := lo_tab _ _
  have du (k : N M) (h : k < lo u) :
      pattern u k = upperTemplate z i D rank1 0 (lowerRecord w₀ k) (middleCandidate n 0) := by
    unfold pattern
    rw [bottom_demand_read z i D rank1 w₀ n (ul ▸ h),lo_cp]
  have dv (k : N M) (h : k < lo v) :
      pattern v k = topTemplate z i j D rank2 n (useUpper w₂ k) := by
    unfold pattern
    rw [top_demand_read z i j D rank2 w₂ n (vl ▸ h),lo_cp]
  have eu (k : N M) (h : k < lo u) : Variable (pattern u k) := by
    rw [du _ h]
    exact upper_variable _ _ _ _ _ _ _
  have ev (k : N M) (h : k < lo v) : Variable (pattern v k) := by
    rw [dv _ h]
    exact top_template_var _ _ _ _ _ _ _
  have uu (a b : N M) (ah : a < lo u) (bh : b < lo u) (ne : a ≠ b) :
      DistinctWords (pattern u a) (pattern u b) := by
    rw [du _ ah,du _ bh]
    exact bottom_templates z i D raw rank1 w₀ n (llt (cpR _ _) bn) (ul ▸ ah) (low_diff a b (ul ▸ ah) (ul ▸ bh) ne)
  have vv (a b : N M) (ah : a < lo v) (bh : b < lo v) (ne : a ≠ b) :
      DistinctWords (pattern v a) (pattern v b) := by
    rw [dv _ ah,dv _ bh]
    apply top_templates
    intro e
    exact high_diff a b (vl ▸ ah) (vl ▸ bh) ne (visible _ _
      (ll (lo_le_self _) (ll (look_le_self _ _) (cpL _ _)))
      (ll (lo_le_self _) (ll (look_le_self _ _) (cpL _ _))) e)
  have cross (a b : N M) (ah : a < lo u) (bh : b < lo v) :
      DistinctWords (pattern u a) (pattern v b) := by
    rw [du _ ah,dv _ bh]
    exact sectors_distinct z i j D sectors _ _ _
  obtain ⟨m,mp,mb,h,g⟩ := mixed_lookup table lookup u v part bound eu ev uu vv cross
  refine ⟨n,m,mp,mb,middle_candidate_valid _ _ _ _ _,?_,?_⟩
  · intro k kh
    have e := h k (ul.symm ▸ kh)
    have t : cp (plus m 0) (hi (middleCandidate n 0)) = middleCandidate n m := by simp [middleCandidate]
    unfold address desired at e
    rw [du _ (ul.symm ▸ kh),upper_template_exact,t,bottom_demand_read z i D rank1 w₀ n kh,hi_cp] at e
    exact e
  · intro k kh
    have e := g k (vl.symm ▸ kh)
    unfold address desired at e
    rw [dv _ (vl.symm ▸ kh),top_template_eval,top_demand_read z i j D rank2 w₂ n kh,hi_cp] at e
    exact e

end IU4101MiddlePlacement
