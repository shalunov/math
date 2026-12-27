import IU4101UpperWordRoster
import IU4101PhysicalMainWindow

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101OrderedNumericWords
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101UpperRenderedWord
open IU4101UpperWordRoster IU4101LowerFamilyPlacement IU4101PhysicalMainWindow IU4102.Native Classical
noncomputable section
namespace IU4101UpperFieldRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 18000

def Hits (w : N M) (a : N M) := ∃ j : N M, j < lo w ∧ look w j = a

theorem hits_left {a x : N M} (b : N M) :
    Hits a x → Hits (append a b) x := by
  rintro ⟨j,h,q⟩
  have pre := append_left a b
  exact ⟨j,tll h pre.1,(pre.2 _ h).trans q⟩

theorem hits_right (a : N M) {b x : N M} :
    Hits b x → Hits (append a b) x := by
  rintro ⟨j,h,q⟩
  exact ⟨plus (lo a) j,(append_length _ _).symm ▸ plus_strict_right _ h,(append_read_right _ _ h).trans q⟩

theorem join_hit {w n i a : N M} (hi : i < n) (h : Hits (IU4101LowerFamilyPlacement.word w i) a) :
    Hits (names w n) a := by
  obtain ⟨j,hj,r⟩ := h
  obtain ⟨k,hk,eq⟩ := covers_names w n i j hi hj
  exact ⟨k,hk,eq.trans r⟩

def keyRow (p : N M) := tab (lo (triples p)) (fun i => lo (look (triples p) i))
theorem key_row_code {p : Γ → N M} (dp : Num A p) : Num A (fun x => keyRow (p x)) :=
  let t := dp.hi.hi.hi.hi.hi.hi
  t.lo.tab (t.up.look (Num.norm (V.last A))).lo

theorem key_row_hit (p : N M) {j : N M} (hj : j < lo (triples p)) :
    Hits (keyRow p) (lo (look (triples p) j)) :=
  ⟨j,(lo_tab _ _).symm ▸ hj,look_tab (a:=fun i => lo (look (triples p) i))
    (graph_exists (((Num.const (triples p)).look (Num.norm (V.root M))).lo)) hj⟩

def wordRow (P : RawPlan M) (p : N M) :=
  append (snoc (snoc (IU4101RecordKeyFilter.emptyNum M) (main p)) (liftedParent P p))
    (tab (lo (triples p)) (fun i => hi (hi (look (triples p) i))))

theorem word_row_code (P : RawPlan M) {p : Γ → N M} (dp : Num A p) :
    Num A (fun x => wordRow P (p x)) :=
  let l := dp.hi.hi.hi.hi.hi.hi
  let a := snoc_code (snoc_code (Num.const (IU4101RecordKeyFilter.emptyNum M)) dp.hi.hi.hi.hi.hi.lo)
    (lifted_parent_code P dp)
  append_code a (l.lo.tab (l.up.look (Num.norm (V.last A))).hi.hi)

theorem hits_snoc (l x : N M) : Hits (snoc l x) x :=
  ⟨lo l,by rw [snoc_len]; exact next _,snoc_read_last _ _⟩

theorem older_snoc {l x : N M} (y : N M) (h : Hits l x) : Hits (snoc l y) x := by
  obtain ⟨j,hj,r⟩ := h
  exact ⟨j,by rw [snoc_len]; exact IU823FO.trans hj (next _),(snoc_read_old _ _ hj).trans r⟩

theorem word_row_hits (P : RawPlan M) (p : N M) :
    Hits (wordRow P p) (main p) ∧ Hits (wordRow P p) (liftedParent P p) ∧
      ∀ j : N M, j < lo (triples p) → Hits (wordRow P p) (hi (hi (look (triples p) j))) := by
  refine ⟨hits_left _ (older_snoc _ (hits_snoc _ _)),hits_left _ (hits_snoc _ _),fun j hj => ?_⟩
  apply hits_right
  exact ⟨j,(lo_tab _ _).symm ▸ hj,look_tab (a:=fun i => hi (hi (look (triples p) i)))
    (graph_exists (((Num.const (triples p)).look (Num.norm (V.root M))).hi.hi)) hj⟩

def keyRows (w : N M) :=
  tab (lo w) (fun i => cp 0 (keyRow (look w i)))
def wordRows (P : RawPlan M) (w : N M) :=
  tab (lo w) (fun i => cp 0 (wordRow P (look w i)))

theorem key_rows_code {w : Γ → N M} (dw : Num A w) : Num A (fun x => keyRows (w x)) :=
  dw.lo.tab ((Num.const 0).cp (key_row_code (dw.up.look (Num.norm (V.last A)))))
theorem word_rows_code (P : RawPlan M) {w : Γ → N M} (dw : Num A w) : Num A (fun x => wordRows P (w x)) :=
  dw.lo.tab ((Num.const 0).cp (word_row_code P (dw.up.look (Num.norm (V.last A)))))

theorem key_rows_read {w i : N M} (h : i < lo w) :
    IU4101LowerFamilyPlacement.word (keyRows w) i = keyRow (look w i) := by
  unfold IU4101LowerFamilyPlacement.word keyRows
  rw [look_tab (a:=fun j => cp 0 (keyRow (look w j)))
    (graph_exists ((Num.const 0).cp (key_row_code ((Num.const w).look (Num.norm (V.root M)))))) h,hi_cp]

theorem word_rows_read (P : RawPlan M) {w i : N M} (h : i < lo w) :
    IU4101LowerFamilyPlacement.word (wordRows P w) i = wordRow P (look w i) := by
  unfold IU4101LowerFamilyPlacement.word wordRows
  rw [look_tab (a:=fun j => cp 0 (wordRow P (look w j)))
    (graph_exists ((Num.const 0).cp (word_row_code P ((Num.const w).look (Num.norm (V.root M)))))) h,hi_cp]

def allKeys (w : N M) := names (keyRows w) (lo w)
def allWords (P : RawPlan M) (w : N M) := names (wordRows P w) (lo w)

theorem all_key_names {w i j : N M} (hi : i < lo w) (hj : j < lo (triples (look w i))) :
    Hits (allKeys w) (lo (look (triples (look w i)) j)) :=
  join_hit hi ((key_rows_read hi).symm ▸ key_row_hit (look w i) hj)

theorem all_word_names (P : RawPlan M) {w i : N M} (hi : i < lo w) :
    Hits (allWords P w) (main (look w i)) ∧ Hits (allWords P w) (liftedParent P (look w i)) ∧
      ∀ j : N M, j < lo (triples (look w i)) → Hits (allWords P w) (IU823FO.hi (IU823FO.hi (look (triples (look w i)) j))) := by
  have h := word_row_hits P (look w i)
  refine ⟨join_hit hi ((word_rows_read P hi).symm ▸ h.1),
    join_hit hi ((word_rows_read P hi).symm ▸ h.2.1),
    fun j hj => join_hit hi ((word_rows_read P hi).symm ▸ h.2.2 j hj)⟩

def completeTestWord (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) :=
  append (allKeys w) (testsForWords P T B C E D s r (allWords P w))

theorem complete_test_word_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r w : Γ → N M} (ds : Num A s) (dr : Num A r) (dw : Num A w) :
    Num A (fun x => completeTestWord P T B C E (D x) (s x) (r x) (w x)) :=
  append_code (names_code (key_rows_code dw) dw.lo)
    (tests_for_words_code P T B C E d ds dr (names_code (word_rows_code P dw) dw.lo))

theorem test_word_has_keys (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) {i j : N M}
    (ht : i < lo w) (hj : j < lo (triples (look w i))) :
    Hits (completeTestWord P T B C E D s r w) (lo (look (triples (look w i)) j)) :=
  hits_left _ (all_key_names ht hj)

theorem test_word_has_pair (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) {a b : N M}
    (ha : Hits (allWords P w) a) (hb : Hits (allWords P w) b) :
    Hits (completeTestWord P T B C E D s r w) (pairTest P T B C E D s r a b) := by
  obtain ⟨i,hi,ea⟩ := ha
  obtain ⟨j,hj,eb⟩ := hb
  have h := tests_for_pair P T B C E D s r (allWords P w) hi hj
  rw [ea,eb] at h
  exact hits_right _ h

theorem actual_window_hits (P : RawPlan M) (q A a : N M) (h : Hits A a) :
    Hits (IU4101PhysicalLabelWord.physicalWord P (setMain q A)) a := by
  obtain ⟨k,kA,eq⟩ := h
  obtain ⟨m,hm⟩ := inserted_main_window P q A
  obtain ⟨l,r⟩ := hm k kA
  exact ⟨plus m k,l,r.trans eq⟩

end IU4101UpperFieldRoster
