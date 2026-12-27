import IU4101MiddleLabel
import IU4101ThirdRecordVisibility

open IU16410 IU823FO IU4101ADRecoding IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords
open IU4101ThirdAlphabet IU4101ThirdProfile IU4101ThirdRecords IU4101ThirdRestriction
open IU4101DenseMixed (pair_split)
open IU4101MiddleLabel IU4101OrderedNumericWords IU4101TwoSortStage
open IU4101FirstSuccessorRestriction IU4101DualSuccessorPlacement IU4101LookupBank IU4101LookupSeparation Classical
noncomputable section
namespace IU4101ThirdTopPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def mark (k : N M) := S (cp 0 k)
def marks (w : N M) := tab (lo w) (fun j => mark (look w j))
def oldRecord (w k : N M) := lo (look w k)
def bank (w : N M) :=
  iter (0 : N M) (fun j a => append a (marks (middleWord (oldRecord w j))))
def markerBank (w : N M) := bank w (lo w)

theorem mark_code {k : Γ → N M} (dk : Num A k) : Num A (fun t => mark (k t)) :=
  ((Num.const 0).cp dk).s
theorem marks_code {w : Γ → N M} (dw : Num A w) : Num A (fun t => marks (w t)) :=
  dw.lo.tab (mark_code (dw.up.look (Num.norm (V.last A))))

theorem mark_read (w : N M) {k : N M} (h : k < lo w) :
    look (marks w) k = mark (look w k) :=
  look_tab (a:=fun k => mark (look w k))
    (graph_exists (mark_code ((Num.const w).look (Num.norm (V.root M))))) h

private theorem bank_step (w : N M) :
    Step (fun j a => append a (marks (middleWord (oldRecord w j)))) := fun dj da =>
  append_code da (marks_code (middle_word_code ((Num.const w).look dj).lo))

theorem bank_code {w n : Γ → N M} (dw : Num A w) (dn : Num A n) :
    Num A (fun t => bank (w t) (n t)) :=
  Num.iter (s:=fun t j a => append a (marks (middleWord (oldRecord (w t) j)))) (Num.const 0) dn
    (append_code (Num.norm (V.last A.up)) (marks_code (middle_word_code
      (dw.up.up.look (Num.norm (V.last A)).up).lo)))

theorem bank_succ (w n : N M) :
    bank w (S n) = append (bank w n) (marks (middleWord (oldRecord w n))) :=
  iter_succ _ (bank_step w) n

/-- All singleton tests for the entire flattened word of every actual
    selected predecessor are in one new finite main word. -/
theorem bank_covers (w n : N M) :
    ∀ i : N M, i < n → ∀ k : N M, k < lo (middleWord (oldRecord w i)) →
      ∃ a : N M, a < lo (bank w n) ∧ look (bank w n) a = mark (look (middleWord (oldRecord w i)) k) := by
  apply IU823FO.D.ind (r:=fun n => ∀ i : N M, i < n → ∀ k : N M, k < lo (middleWord (oldRecord w i)) →
    ∃ a : N M, a < lo (bank w n) ∧ look (bank w n) a = mark (look (middleWord (oldRecord w i)) k)) _ _ _ n
  · apply IU823FO.D.allN
    let n := (Num.norm (V.root M)).up
    let i := Num.norm (V.last (base M))
    refine (i.lt n).imp ?_
    apply IU823FO.D.allN
    let k := Num.norm (V.last (base M).up)
    let word := middle_word_code ((Num.const w).look i).lo
    let b := bank_code (Num.const w) n
    refine (k.lt word.up.lo).imp ?_
    apply IU823FO.D.exN
    let a := Num.norm (V.last (base M).up.up)
    exact (a.lt b.up.up.lo).and ((b.up.up.look a).eq (mark_code (word.up.up.look k.up)))
  · intro i h
    exact (lt0 _ h).elim
  · intro n ih i iH k kH
    rw [bank_succ]
    rcases ltS.mp iH with rfl|ih'
    · let ww := middleWord (oldRecord w i)
      have kn : k < lo (marks ww) := by simpa only [marks,lo_tab] using kH
      refine ⟨plus (lo (bank w i)) k,?_,?_⟩
      · rw [IU4101OrderedNumericWords.append_length]
        exact plus_strict_right _ kn
      · rw [append_read_right _ _ kn,mark_read _ kH]
    · obtain ⟨a,ah,eq⟩ := ih i ih' k kH
      have ini := append_left (bank w n) (marks (middleWord (oldRecord w n)))
      exact ⟨a,tll ah ini.1,(ini.2 _ ah).trans eq⟩

def candidate (v m : N M) := cp m (cp v 0)

def edgeIndex2 (z i j D : M.obj) (rank lower top : N M) :=
  fieldWord rank (lo lower) (hi (label lower)) (lo top)
    (hi (restrictRecord2 z i j D (middleWord lower) top))

def template (z i j D : M.obj) (rank offset lower top : N M) :=
  fieldWord (constField rank) (constField (lo lower)) (constField (hi (label lower)))
    (variableField offset) (constField (hi (restrictRecord2 z i j D (middleWord lower) top)))

theorem template_code {z i j D : Γ → M.obj} {rank off lower top : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (dr : Num A rank)
    (doff : Num A off) (dl : Num A lower) (dt : Num A top) :
    Num A (fun t => template (z t) (i t) (j t) (D t) (rank t) (off t) (lower t) (top t)) :=
  field_word_code ((Num.const 0).cp dr) ((Num.const 0).cp dl.lo)
    ((Num.const 0).cp (label_code dl).hi) ((Num.const 1).cp doff)
    ((Num.const 0).cp (restrict_record2_code dz di dj dd (middle_word_code dl) dt).hi)

theorem template_eval (z i j D : M.obj) (N₀ rank off lower top : N M) :
    index N₀ (template z i j D rank off lower top) =
      edgeIndex2 z i j D rank lower (cp (plus N₀ off) (hi top)) := by
  unfold template edgeIndex2
  rw [render_fields]
  simp [field,constField,variableField,nz,restrictRecord2]

private theorem succ_eq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_is_succ (M : Model.{u}) : (1 : N M) = S 0 := rfl
attribute [local simp] sn succ_eq zero_ne_succ one_is_succ

theorem template_variable (z i j D : M.obj) (rank off lower top : N M) :
    Variable (template z i j D rank off lower top) := by
  obtain ⟨_,_,h3,h4⟩ := IU4101FirstSuccessorPlacement.stages M
  have h := IU823FO.trans h3 h4
  refine ⟨S (S (1 : N M)),by simpa only [template,fieldWord,lo_tab] using h,?_⟩
  unfold template
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField]

theorem candidate_valid (z i j D : M.obj) (v m : N M) : Valid2 z i j D (candidate v m) := by
  unfold Valid2 KeyDistinct candidate
  simp only [hi_cp,lo_zero]
  exact fun k _ kh => (lt0 k kh).elim

theorem marker2_read (z i j D : M.obj) (k : N M) :
    symbol2At z i j D (mark k) = markerSymbol (symbolAt z i D k) := by
  simp [symbol2At,mark,pred_s]

theorem equal_data_reflects (z i j D : M.obj) (v a b : N M)
    (lab : label a = label b)
    (covers : ∀ k : N M, k < lo (middleWord a) → ∃ t : N M, t < lo v ∧
      look v t = mark (look (middleWord a) k))
    (eq : hi (restrictRecord2 z i j D (middleWord a) (candidate v 0)) =
      hi (restrictRecord2 z i j D (middleWord b) (candidate v 0))) :
    packedRecord z i D a = packedRecord z i D b := by
  have ew := (cp_inj (show cp _ _ = cp _ _ from by
    simpa only [restrictRecord2,candidate,hi_cp,lo_cp] using eq)).1
  change restrictWord2 z i j D (middleWord a) v = restrictWord2 z i j D (middleWord b) v at ew
  apply label_word_identifies z i D lab
  intro k kh
  have dl := label_readback lab
  have leng : lo (middleWord a) = lo (middleWord b) := by
    unfold middleWord
    rw [←dl.2.2.1]
    exact front_lengths lab _ (IU823FO.refl _)
  obtain ⟨t,th,et⟩ := covers k kh
  have m := congrArg (fun v => look v t) ew
  rw [restrict_word2_read z i j D _ _ th,restrict_word2_read z i j D _ _ th,et,marker2_read] at m
  let x := symbolAt z i D (look (middleWord a) k)
  let y := symbolAt z i D (look (middleWord b) k)
  have m' : restrictLetter2 z i D (markerSymbol x) (middleWord a) =
    restrictLetter2 z i D (markerSymbol x) (middleWord b) := m
  have vv := (cp_inj m').2
  have digit := congrArg (fun w => look w k) vv
  rw [vec2_read z i D _ kh,vec2_read z i D _ (leng ▸ kh)] at digit
  change rank2Digit (markerSymbol x) x = rank2Digit (markerSymbol x) y at digit
  rw [rank2_marker,rank2_marker,ite_eq_left rfl] at digit
  by_cases e : x = y
  · exact e
  · rw [ite_eq_right e] at digit
    exact (nz digit).elim

theorem actual_templates_separate (z i j D : M.obj) (rank v a b : N M)
    (covers : ∀ k : N M, k < lo (middleWord a) → ∃ t : N M, t < lo v ∧
      look v t = mark (look (middleWord a) k))
    (ne : packedRecord z i D a ≠ packedRecord z i D b) :
    DistinctWords (template z i j D rank 0 a (candidate v 0)) (template z i j D rank 0 b (candidate v 0)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := IU4101FirstSuccessorPlacement.stages M
  have k₁ : (1 : N M) < fieldCount M := IU823FO.trans h₁ (IU823FO.trans h₂ (IU823FO.trans h₃ h₄))
  have k₂ : S (1 : N M) < fieldCount M := IU823FO.trans h₂ (IU823FO.trans h₃ h₄)
  by_cases e : lo a = lo b
  · by_cases e' : hi (label a) = hi (label b)
    · have ll : label a = label b := by
        have low : lo (label a) = lo (label b) := by simpa only [label,lo_cp] using e
        calc
          label a = cp (lo (label a)) (hi (label a)) := (pair_split _).symm
          _ = cp (lo (label b)) (hi (label b)) := by rw [low,e']
          _ = label b := pair_split _
      apply visible_offset_separates (i:=S (S (S (1 : N M))))
      · simpa only [template,fieldWord,lo_tab] using h₄
      · simpa only [template,fieldWord,lo_tab] using h₄
      · unfold template
        rw [field_read _ _ _ _ _ h₄,field_read _ _ _ _ _ h₄]
        simpa [fields,constField] using
          (fun eq => ne (equal_data_reflects z i j D v a b ll covers eq))
    · apply visible_offset_separates (i:=S (1 : N M))
      · simpa only [template,fieldWord,lo_tab] using k₂
      · simpa only [template,fieldWord,lo_tab] using k₂
      · unfold template
        rw [field_read _ _ _ _ _ k₂,field_read _ _ _ _ _ k₂]
        simpa [fields,constField] using e'
  · apply visible_offset_separates (i:=(1 : N M))
    · simpa only [template,fieldWord,lo_tab] using k₁
    · simpa only [template,fieldWord,lo_tab] using k₁
    · unfold template
      rw [field_read _ _ _ _ _ k₁,field_read _ _ _ _ _ k₁]
      simpa [fields,constField] using e

def demand2 (z i j D : M.obj) (rank w v : N M) :=
  tab (lo w) (fun k => cp (template z i j D rank 0 (oldRecord w k) (candidate v 0)) (hi (look w k)))

theorem demand2_read (z i j D : M.obj) (rank w v : N M) {k : N M} (h : k < lo w) :
    look (demand2 z i j D rank w v) k =
      cp (template z i j D rank 0 (oldRecord w k) (candidate v 0)) (hi (look w k)) := by
  let d := (Num.const w).look (Num.norm (V.root M))
  have t := template_code (V.const z) (V.const i) (V.const j) (V.const D)
    (Num.const rank) (Num.const 0) d.lo (Num.const (candidate v 0))
  exact look_tab (a:=fun k => cp (template z i j D rank 0 (oldRecord w k) (candidate v 0))
    (hi (look w k))) (graph_exists (t.cp d.hi)) h

/-- Actual new rank-two vertex with a legal real record and prescribed
    bits to any internally finite family of semantically distinct
    preceding vertices. Same table as the existing two physical sorts;
    every input demand is realized, not preassumed feasible. -/
theorem actual_top_extension (z i j D : M.obj) (table : Real M) (lookup : UniformLookup table)
    (rank w part bound : N M)
    (diff : ∀ a b : N M, a < lo w → b < lo w → a ≠ b →
      packedRecord z i D (oldRecord w a) ≠ packedRecord z i D (oldRecord w b)) :
    ∃ m : N M, lo m = part ∧ bound < m ∧ Valid2 z i j D (candidate (markerBank w) m) ∧
      ∀ k : N M, k < lo w → bit table (edgeIndex2 z i j D rank (oldRecord w k)
        (candidate (markerBank w) m)) = IU823FO.bool (hi (look w k)) := by
  let v := markerBank w
  let d := demand2 z i j D rank w v
  have len : lo d = lo w := lo_tab _ _
  have read (k : N M) (kh : k < lo d) :
      pattern d k = template z i j D rank 0 (oldRecord w k) (candidate v 0) := by
    unfold pattern
    rw [demand2_read z i j D rank w v (len ▸ kh),lo_cp]
  have var (k : N M) (kh : k < lo d) : Variable (pattern d k) := by
    rw [read k kh]
    exact template_variable _ _ _ _ _ _ _ _
  have dk (a b : N M) (ah : a < lo d) (bh : b < lo d) (ne : a ≠ b) :
      DistinctWords (pattern d a) (pattern d b) := by
    rw [read a ah,read b bh]
    exact actual_templates_separate z i j D rank v (oldRecord w a) (oldRecord w b)
      (bank_covers w (lo w) a (len ▸ ah)) (diff a b (len ▸ ah) (len ▸ bh) ne)
  obtain ⟨m,mp,mb,tm⟩ := lookup d part bound var dk
  refine ⟨m,mp,mb,candidate_valid _ _ _ _ _ _,fun k kh => ?_⟩
  have e := tm k (len.symm ▸ kh)
  have cm : cp (plus m 0) (hi (candidate v 0)) = candidate v m := by simp [candidate]
  unfold address desired at e
  rw [read k (len.symm ▸ kh),template_eval,cm,demand2_read z i j D rank w v kh,hi_cp] at e
  exact e

end IU4101ThirdTopPlacement
