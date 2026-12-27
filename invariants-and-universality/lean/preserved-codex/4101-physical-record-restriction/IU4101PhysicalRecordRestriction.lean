import IU4101RenderedRestrictionWords
import IU4101PhysicalKeyBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101OrdinalAlphabet
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101NumericBorel IU4101ParentWordLift
open IU4101FirstAlphabetBorel IU4101FiniteRenderBorel IU4101SuccessorDigitBorel IU4101SuccessorRenderPrimitives
open IU4101SuccessorDigits IU4101RenderVectors IU4101ActualSuccessorNOR IU4101PhysicalKeyBorel
open IU4101RenderedRestrictionWords IU4101RecordKeyFilter IU4101SuccessorRecords IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalRecordRestriction
universe u
variable {M : Model.{u}} {R : M.obj} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 17000

/- Shared packet: lower, upper, test word, (optional physical parent, successor record).
   An absent parent has tag zero. A present parent is (1,label,rank,old word).
   The record is (integer, main word, ordered distinct-key triples). -/
def parentPart (q : N M) := lo (datum q)
def recordPart (q : N M) := hi (datum q)
def parentLabel (q : N M) := lo (hi (parentPart q))
def parentRank (q : N M) := lo (hi (hi (parentPart q)))
def parentWord (q : N M) := hi (hi (hi (parentPart q)))
def integer (q : N M) := lo (recordPart q)
def main (q : N M) := lo (hi (recordPart q))
def triples (q : N M) := hi (hi (recordPart q))
def putWord (q w : N M) := cp (sRank q) (cp (rRank q) (cp (tests q) w))
theorem put_word_code {q w : Γ → N M} (dq : Num A q) (dw : Num A w) :
    Num A (fun x => putWord (q x) (w x)) := dq.lo.cp (dq.hi.lo.cp (dq.hi.hi.lo.cp dw))

/-- Apply the actual original canonical lift to each parent letter,
    retaining its original order and original structural ownership. -/
def liftedParent (P : RawPlan M) (q : N M) :=
  tab (lo (parentWord q)) (fun j => liftName P (parentRank q) (rRank q) (look (parentWord q) j))

theorem lifted_parent_code (P : RawPlan M) : MapCode (liftedParent P) := by
  intro Γ A q d
  let w := d.hi.hi.hi.lo.hi.hi.hi
  let u := d.hi.hi.hi.lo.hi.hi.lo
  exact w.lo.tab (lift_name_code P u.up d.hi.lo.up (w.up.look (Num.norm (V.last A))))

theorem lifted_parent_read (P : RawPlan M) (q : N M) {j : N M} (h : j < lo (parentWord q)) :
    look (liftedParent P q) j = liftName P (parentRank q) (rRank q) (look (parentWord q) j) :=
  look_tab (a:=fun i => liftName P (parentRank q) (rRank q) (look (parentWord q) i))
    (graph_exists (lift_name_code P (Num.const (parentRank q)) (Num.const (rRank q)) ((Num.const (parentWord q)).look
      (Num.norm (V.root M))))) h

def renderParent (P : RawPlan M) (T B C E D : M.obj) (q : N M) : N M :=
  if lo (parentPart q) = 0 then cp 0 0
  else cp 1 (cp (parentLabel q) (wordRender P T B C E D (putWord q (liftedParent P q))))

theorem render_parent_code (P : RawPlan M) (T B C E : M.obj) : Internal (renderParent P T B C E) :=
  fun d q => Num.cond (q.hi.hi.hi.lo.lo.eq (Num.const 0)) (Num.const (cp 0 0))
    ((Num.const 1).cp (q.hi.hi.hi.lo.hi.lo.cp
      (word_render_code P T B C E d (put_word_code q (lifted_parent_code P q)))))

theorem render_parent_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Graph R P.X (renderParent P T B C₀ E) := by
  let m := (word_render_graph basis diagram tw lad ha).pull
    (g:=fun q => putWord q (liftedParent P q)) (fun q => put_word_code q (lifted_parent_code P q))
  let lbl := static P basis (f:=parentLabel) (fun q => q.hi.hi.hi.lo.hi.lo)
  let put := (Graph.pair P basis lbl m).after (static P basis (f:=fun q => cp 1 q)
    (fun q => (Num.const 1).cp q))
  let absent := Presented.static P basis (B:=fun q => lo (parentPart q) = 0)
    (fun q => q.hi.hi.hi.lo.lo.eq (Num.const 0))
  exact (Graph.ite P absent (static P basis (f:=fun _ => cp 0 0) (fun _ => Num.const (cp 0 0))) put).congr
    (fun _ _ _ => by simp only [renderParent])

def retainedInput (q : N M) := cp (sRank q) (cp (tests q) (triples q))
theorem retained_input_code : MapCode (retainedInput (M:=M)) :=
  fun q => q.lo.cp (q.hi.hi.lo.cp q.hi.hi.hi.hi.hi.hi)

def retainedList (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  retained P B C E D (retainedInput q)

theorem retained_list_code (P : RawPlan M) (B C E : M.obj) : Internal (retainedList P B C E) :=
  fun d q => retained_code P B C E d (retained_input_code q)

/- A triple packet is ((physical input, retained old indices), retained position). -/
def original (z : N M) := lo (lo z)
def entryOld (z : N M) := look (triples (original z)) (look (hi (lo z)) (hi z))
def entryKeyInput (z : N M) := cp (sRank (original z)) (cp (tests (original z)) (lo (entryOld z)))
def entryWordInput (z : N M) := putWord (original z) (hi (hi (entryOld z)))

theorem entry_old_code : MapCode (entryOld (M:=M)) :=
  fun z => z.lo.lo.hi.hi.hi.hi.hi.hi.look (z.lo.hi.look z.hi)
theorem entry_key_input_code : MapCode (entryKeyInput (M:=M)) :=
  fun z => z.lo.lo.lo.cp (z.lo.lo.hi.hi.lo.cp (entry_old_code z).lo)
theorem entry_word_input_code : MapCode (entryWordInput (M:=M)) :=
  fun z => put_word_code z.lo.lo (entry_old_code z).hi.hi

/-- The key is replaced by the whole ordered list of its positions
    in U (not one chosen position); its integer remains a distinct
    field and its word is rendered independently. -/
def renderTriple (P : RawPlan M) (T B C E D : M.obj) (z : N M) :=
  cp (key_positions P B C E D (entryKeyInput z))
    (cp (lo (hi (entryOld z))) (wordRender P T B C E D (entryWordInput z)))

theorem render_triple_code (P : RawPlan M) (T B C E : M.obj) : Internal (renderTriple P T B C E) :=
  fun d z => (key_positions_code P B C E d (entry_key_input_code z)).cp
    ((entry_old_code z).hi.lo.cp (word_render_code P T B C E d (entry_word_input_code z)))

theorem render_triple_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Graph R P.X (renderTriple P T B C₀ E) :=
  Graph.pair P basis ((key_positions_graph basis diagram tw lad ha).pull entry_key_input_code)
    (Graph.pair P basis (static P basis (f:=fun z => lo (hi (entryOld z))) fun d => (entry_old_code d).hi.lo)
      ((word_render_graph basis diagram tw lad ha).pull entry_word_input_code))

def keptRows (P : RawPlan M) (T B C E D : M.obj) (q : N M) :=
  let z := cp q (retainedList P B C E D q)
  collect (renderTriple P T B C E) D z (lo (hi z))

theorem kept_rows_code (P : RawPlan M) (T B C E : M.obj) : Internal (keptRows P T B C E) :=
  fun d q =>
    let z := q.cp (retained_list_code P B C E d q)
    collect_code (render_triple_code P T B C E) d z z.hi.lo

theorem kept_rows_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (keptRows P T B C₀ E) :=
  (Graph.pair P basis (static P basis (f:=id) fun d => d)
    ((retained_graph basis diagram tw lad ha).pull retained_input_code)).after
    (collect_graph P basis (render_triple_code P T B C₀ E) (render_triple_graph basis diagram tw lad ha)
      (n:=fun z => lo (hi z)) (fun z => z.hi.lo))

/-- The full original ordered b|U: scalar m; optional separate
    parent label and lifted-rendered parent word; separate rendered
    main word; and exactly the kept triples with all key positions,
    integer field and separately rendered word. There is no field
    left over from a discarded triple. -/
def restriction (P : RawPlan M) (T B C E D : M.obj) (q : N M) :=
  cp (integer q) (cp (renderParent P T B C E D q)
    (cp (wordRender P T B C E D (putWord q (main q))) (keptRows P T B C E D q)))

theorem restriction_code (P : RawPlan M) (T B C E : M.obj) : Internal (restriction P T B C E) :=
  fun d q => q.hi.hi.hi.hi.lo.cp ((render_parent_code P T B C E d q).cp
    ((word_render_code P T B C E d (put_word_code q q.hi.hi.hi.hi.hi.lo)).cp (kept_rows_code P T B C E d q)))

/-- One original signed-basis Borel graph for complete physical
    successor restriction with every internal finite length allowed. -/
theorem restriction_borel {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (restriction P T B C₀ E) :=
  Graph.pair P basis (static P basis (f:=integer) fun d => d.hi.hi.hi.hi.lo)
    (Graph.pair P basis (render_parent_graph basis diagram tw lad ha)
      (Graph.pair P basis ((word_render_graph basis diagram tw lad ha).pull
        (g:=fun q => putWord q (main q)) (fun d => put_word_code d d.hi.hi.hi.hi.hi.lo))
        (kept_rows_graph basis diagram tw lad ha)))

theorem kept_rows_read (P : RawPlan M) (T B C E D : M.obj) (q : N M) :
    lo (keptRows P T B C E D q) = lo (retainedList P B C E D q) ∧
    ∀ i : N M, i < lo (retainedList P B C E D q) → look (keptRows P T B C E D q) i =
      renderTriple P T B C E D (cp (cp q (retainedList P B C E D q)) i) := by
  have e : hi (cp q (retainedList P B C E D q)) = retainedList P B C E D q := hi_cp _ _
  refine ⟨(collect_length (render_triple_code P T B C E) _ _ _).trans (congrArg lo e),fun i h => ?_⟩
  exact collect_read (render_triple_code P T B C E) _ _ _ i (congrArg lo e |>.symm ▸ h)

theorem emitted_triples_exact {P : RawPlan M} {T B C E D : M.obj} {q : N M}
    (sa : active P (sRank q)) (d : Distinct P B C E D (sRank q) (triples q)) :
    let f := retainedList P B C E D q
    let out := hi (hi (hi (restriction P T B C E D q)))
    lo out = lo f ∧
      (∀ i j : N M, i < j → j < lo f → look f i < look f j) ∧
      (∀ k : N M, (∃ t : N M, t < lo f ∧ look f t = k) ↔
        k < lo (triples q) ∧ Seen P B C E D (sRank q) (tests q) (triples q) k) ∧
      ∀ i : N M, i < lo f →
        let z := cp (cp q f) i
        let w := look out i
        lo w = key_positions P B C E D (entryKeyInput z) ∧
          lo (hi w) = lo (hi (look (triples q) (look f i))) ∧
          hi (hi w) = wordRender P T B C E D (entryWordInput z) := by
  have et : retainedList P B C E D q = filterIndex P B C E D (sRank q) (tests q) (triples q) := by
    unfold retainedList
    simpa only [retainedInput,lo_cp,hi_cp] using retained_exact
      (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (q:=retainedInput q) (by simpa only [retainedInput,lo_cp] using sa)
  have f := exact_key_filter d (U:=tests q)
  obtain ⟨len,rd⟩ := kept_rows_read P T B C E D q
  simp only [restriction,hi_cp]
  refine ⟨len,?_,?_,fun i h => ?_⟩
  · rw [et]
    exact f.2.1
  · rw [et]
    exact f.2.2.1
  · rw [rd i h]
    simp only [renderTriple,lo_cp,hi_cp,entryOld,original]
    exact ⟨trivial,trivial,trivial⟩


theorem exact_parent_lift {P : RawPlan M} {B C E D : M.obj} {q i : N M}
    (hi : i < lo (parentWord q)) :
    Lift (P:=P) B C E D (parentRank q) (rRank q)
      (symbolAt P B C E D (parentRank q) (look (parentWord q) i))
      (symbolAt P B C E D (rRank q) (look (liftedParent P q) i)) := by
  rw [lifted_parent_read P q hi]
  exact ⟨_,rfl,rfl⟩

theorem restriction_fields_exact (P : RawPlan M) (T B C E D : M.obj) (q : N M) :
    let out := restriction P T B C E D q
    lo out = integer q ∧ lo (hi out) = renderParent P T B C E D q ∧
      lo (hi (hi out)) = wordRender P T B C E D (putWord q (main q)) ∧
      hi (hi (hi out)) = keptRows P T B C E D q := by
  simp only [restriction,lo_cp,hi_cp,and_self]

end IU4101PhysicalRecordRestriction
