import IU4101PhysicalInteger

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101NumericBorel
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101MarkerOwnership
open IU4101FiniteRenderBorel IU4101RenderVectors IU4101OrderedNumericWords
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalInteger Classical
noncomputable section
namespace IU4101PhysicalLabelWord
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def oldTriple (q i : N M) := look (triples q) i
theorem old_triple_code {q i : Γ → N M} (dq : Num A q) (di : Num A i) :
    Num A (fun x => oldTriple (q x) (i x)) :=
  dq.hi.hi.hi.hi.hi.hi.look di

def tripleNumberLength (q i : N M) :=
  cp (lo (hi (oldTriple q i))) (lo (hi (hi (oldTriple q i))))

theorem triple_number_length_code {q i : Γ → N M} (dq : Num A q) (di : Num A i) :
    Num A (fun x => tripleNumberLength (q x) (i x)) :=
  let v := old_triple_code dq di
  v.hi.lo.cp v.hi.hi.lo

def tripleTail (q : N M) :=
  tab (lo (triples q)) (tripleNumberLength q)

theorem triple_tail_code {q : Γ → N M} (d : Num A q) : Num A (fun x => tripleTail (q x)) :=
  d.hi.hi.hi.hi.hi.hi.lo.tab (triple_number_length_code d.up (Num.norm (V.last A)))

def optionalParentLabel (q : N M) :=
  if lo (parentPart q) = 0 then cp 0 0
  else cp 1 (cp (parentLabel q) (lo (parentWord q)))

theorem optional_parent_label_code {q : Γ → N M} (d : Num A q) :
    Num A (fun x => optionalParentLabel (q x)) :=
  let p := d.hi.hi.hi.lo
  Num.cond (p.lo.eq (Num.const 0)) (Num.const (cp 0 0)) ((Num.const 1).cp (p.hi.lo.cp p.hi.hi.hi.lo))

/-- Exact ordered label, via the original visible m and the delimited
    finite integer data (optional parent label+length, main length,
    and one ordered pair of t and length per triple). -/
def physicalLabel (q : N M) :=
  cp (integer q) (cp (optionalParentLabel q) (cp (lo (main q)) (tripleTail q)))

theorem label_code {q : Γ → N M} (d : Num A q) : Num A (fun x => physicalLabel (q x)) :=
  d.hi.hi.hi.hi.lo.cp ((optional_parent_label_code d).cp (d.hi.hi.hi.hi.hi.lo.lo.cp (triple_tail_code d)))

theorem label_fields (q : N M) :
    lo (physicalLabel q) = integer q ∧ lo (hi (physicalLabel q)) = optionalParentLabel q ∧
    lo (hi (hi (physicalLabel q))) = lo (main q) ∧
    lo (hi (hi (hi (physicalLabel q)))) = lo (triples q) ∧
    ∀ j : N M, j < lo (triples q) → look (hi (hi (hi (physicalLabel q)))) j = tripleNumberLength q j := by
  simp only [physicalLabel,lo_cp,hi_cp,true_and]
  exact ⟨lo_tab _ _,fun j h => look_tab (graph_exists (triple_number_length_code (Num.const q) (Num.norm (V.root M)))) h⟩

theorem label_vary (q n : N M) : physicalLabel (vary q n) = cp n (hi (physicalLabel q)) := by
  have t : tripleNumberLength (vary q n) = tripleNumberLength q := by
    funext j
    simp only [tripleNumberLength,oldTriple,triples_vary]
  simp only [physicalLabel,integer_vary,optionalParentLabel,parent_vary,parentWord,parentLabel,main_vary,hi_cp,
    tripleTail,t,triples_vary]

def initialWord (P : RawPlan M) (q : N M) :=
  if lo (parentPart q) = 0 then main q else append (liftedParent P q) (main q)

theorem initial_word_code (P : RawPlan M) {q : Γ → N M} (d : Num A q) :
    Num A (fun x => initialWord P (q x)) :=
  let m := d.hi.hi.hi.hi.hi.lo
  Num.cond (d.hi.hi.hi.lo.lo.eq (Num.const 0)) m (append_code (lifted_parent_code P d) m)

def entryMarker (P : RawPlan M) (q j : N M) :=
  markName P (sRank q) (rRank q) (lo (oldTriple q j))

theorem entry_marker_code (P : RawPlan M) {q j : Γ → N M} (d : Num A q) (dj : Num A j) :
    Num A (fun x => entryMarker P (q x) (j x)) :=
  mark_name_code P d.lo d.hi.lo (old_triple_code d dj).lo

def addEntry (P : RawPlan M) (q j w : N M) :=
  append (snoc w (entryMarker P q j)) (hi (hi (oldTriple q j)))

theorem add_entry_code (P : RawPlan M) {q j w : Γ → N M} (d : Num A q) (dj : Num A j) (dw : Num A w) :
    Num A (fun x => addEntry P (q x) (j x) (w x)) :=
  append_code (snoc_code dw (entry_marker_code P d dj)) (old_triple_code d dj).hi.hi

theorem add_entry_step (P : RawPlan M) (q : N M) : Step (addEntry P q) :=
  fun j w => add_entry_code P (Num.const q) j w

def wordPrefix (P : RawPlan M) (q : N M) :=
  iter (initialWord P q) (addEntry P q)

/-- The actual original U(b), with all finite lengths internal. -/
def physicalWord (P : RawPlan M) (q : N M) := wordPrefix P q (lo (triples q))

theorem word_prefix_code (P : RawPlan M) {q n : Γ → N M} (d : Num A q) (dn : Num A n) :
    Num A (fun x => wordPrefix P (q x) (n x)) :=
  Num.iter (s:=fun x j w => addEntry P (q x) j w) (initial_word_code P d) dn
    (add_entry_code P d.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem word_code (P : RawPlan M) {q : Γ → N M} (d : Num A q) :
    Num A (fun x => physicalWord P (q x)) :=
  word_prefix_code P d d.hi.hi.hi.hi.hi.hi.lo

theorem word_prefix_zero (P : RawPlan M) (q : N M) :
    wordPrefix P q 0 = initialWord P q := iter_zero _ (add_entry_step P q)

theorem word_prefix_succ (P : RawPlan M) (q n : N M) :
    wordPrefix P q (S n) = append
      (snoc (wordPrefix P q n) (entryMarker P q n)) (hi (hi (oldTriple q n))) :=
  iter_succ _ (add_entry_step P q) n

theorem word_vary (P : RawPlan M) (q n : N M) : physicalWord P (vary q n) = physicalWord P q := by
  have a : initialWord P (vary q n) = initialWord P q := by
    simp only [initialWord,parent_vary,main_vary,lift_vary]
  have b : addEntry P (vary q n) = addEntry P q := by
    funext j w
    simp only [addEntry,entryMarker,oldTriple,triples_vary,sRank_vary,rRank_vary]
  simp only [physicalWord,wordPrefix,a,b,triples_vary]

end IU4101PhysicalLabelWord
