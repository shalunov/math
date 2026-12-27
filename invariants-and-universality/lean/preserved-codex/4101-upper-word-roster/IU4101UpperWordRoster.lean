import IU4101UpperRenderedWord
import IU4101LowerFamilyPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101RenderedRestrictionWords IU4101UpperRenderedWord IU4101LowerFamilyPlacement IU4102.Native Classical
noncomputable section
namespace IU4101UpperWordRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 18000

def Split (P : RawPlan M) (B C E D : M.obj) (r a b i : N M) :=
  i < lo a ∧ i < lo b ∧ symbolAt P B C E D r (look a i) ≠ symbolAt P B C E D r (look b i)

theorem split_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {r a b i : Γ → N M} (dr : Num A r) (da : Num A a) (db : Num A b) (di : Num A i) :
    IU823FO.D A (fun x => Split P B C E (D x) (r x) (a x) (b x) (i x)) :=
  (di.lt da.lo).and ((di.lt db.lo).and
    ((symbol_at_code P B C E d dr (da.look di)).eq (symbol_at_code P B C E d dr (db.look di))).neg)

def firstSplit (P : RawPlan M) (B C E D : M.obj) (r a b : N M) :=
  pick 0 (TraceP.Least (Split P B C E D r a b))

theorem first_split_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {r a b : Γ → N M} (dr : Num A r) (da : Num A a) (db : Num A b) :
    Num A (fun x => firstSplit P B C E (D x) (r x) (a x) (b x)) := by
  unfold firstSplit TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (split_code P B C E d.up dr.up da.up db.up i)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (split_code P B C E d.up.up dr.up.up da.up.up db.up.up j).neg

theorem first_split_read {P : RawPlan M} {B C E D : M.obj} {r a b : N M}
    (ne : ∃ j, Split P B C E D r a b j) :
    Split P B C E D r a b (firstSplit P B C E D r a b) := by
  obtain ⟨i,hi⟩ := TraceP.least_exists (split_code P B C E (V.const D) (Num.const r)
    (Num.const a) (Num.const b) (Num.norm (V.root M))) ne
  have e : firstSplit P B C E D r a b = i :=
    pick_spec hi (fun _ h => anti (TraceP.Least.le h hi.1) (TraceP.Least.le hi h.1))
  exact e.symm ▸ hi.1

def pairTest (P : RawPlan M) (T B C E D : M.obj) (s r a b : N M) :=
  let k := firstSplit P B C E D r a b
  firstWitness P T B C E D s r (look a k) (look b k)

theorem pair_test_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r a b : Γ → N M} (ds : Num A s) (dr : Num A r) (da : Num A a) (db : Num A b) :
    Num A (fun x => pairTest P T B C E (D x) (s x) (r x) (a x) (b x)) :=
  let k := first_split_code P B C E d dr da db
  first_witness_code P T B C E d ds dr (da.look k) (db.look k)

def row (P : RawPlan M) (T B C E D : M.obj) (s r w i : N M) :=
  tab (lo w) (fun j => pairTest P T B C E D s r (look w i) (look w j))

theorem row_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r w i : Γ → N M} (ds : Num A s) (dr : Num A r) (dw : Num A w) (di : Num A i) :
    Num A (fun x => row P T B C E (D x) (s x) (r x) (w x) (i x)) :=
  dw.lo.tab (pair_test_code P T B C E d.up ds.up dr.up (dw.up.look di.up) (dw.up.look (Num.norm (V.last A))))

def matrix (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) :=
  tab (lo w) (fun i => cp 0 (row P T B C E D s r w i))

theorem matrix_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r w : Γ → N M} (ds : Num A s) (dr : Num A r) (dw : Num A w) :
    Num A (fun x => matrix P T B C E (D x) (s x) (r x) (w x)) :=
  dw.lo.tab ((Num.const 0).cp (row_code P T B C E d.up ds.up dr.up dw.up (Num.norm (V.last A))))

def testsForWords (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) :=
  names (matrix P T B C E D s r w) (lo w)

theorem tests_for_words_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r w : Γ → N M} (ds : Num A s) (dr : Num A r) (dw : Num A w) :
    Num A (fun x => testsForWords P T B C E (D x) (s x) (r x) (w x)) :=
  names_code (matrix_code P T B C E d ds dr dw) dw.lo

theorem tests_for_pair (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) {i j : N M}
    (hi : i < lo w) (hj : j < lo w) :
    let U := testsForWords P T B C E D s r w
    ∃ k : N M, k < lo U ∧ look U k = pairTest P T B C E D s r (look w i) (look w j) := by
  let rr := row P T B C E D s r w i
  have re : IU4101LowerFamilyPlacement.word (matrix P T B C E D s r w) i = rr := by
    unfold IU4101LowerFamilyPlacement.word matrix
    rw [look_tab (a:=fun i => cp 0 (row P T B C E D s r w i))
      (graph_exists ((Num.const 0).cp (row_code P T B C E (V.const D)
        (Num.const s) (Num.const r) (Num.const w) (Num.norm (V.root M))))) hi,hi_cp]
  have jl : j < lo (IU4101LowerFamilyPlacement.word (matrix P T B C E D s r w) i) := re.symm ▸ (lo_tab _ _).symm ▸ hj
  obtain ⟨k,ku,read⟩ := covers_names (matrix P T B C E D s r w) (lo w) i j hi jl
  rw [re] at read
  have x : look rr j = pairTest P T B C E D s r (look w i) (look w j) :=
    look_tab (a:=fun j => pairTest P T B C E D s r (look w i) (look w j))
      (graph_exists (pair_test_code P T B C E (V.const D) (Num.const s) (Num.const r)
        (Num.const (look w i)) ((Num.const w).look (Num.norm (V.root M))))) hj
  exact ⟨k,ku,read.trans x⟩

/-- A single actual internal word of lower tests distinguishes every
semantically different upper word in a supplied finite roster, across
all three true letter kinds and all internally finite word lengths. -/
theorem all_upper_words_separated {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (pZ : IU4102.val T (rank P.I r) (plane P T r))
    (w : N M) {i j : N M} (hi : i < lo w) (hj : j < lo w)
    (diff : lo (look w i) ≠ lo (look w j) ∨ ∃ b, Split P B C E D r (look w i) (look w j) b) :
    let U := testsForWords P T B C E D s r w
    wordRender P T B C E D (packet s r U (look w i)) ≠
      wordRender P T B C E D (packet s r U (look w j)) := by
  let U := testsForWords P T B C E D s r w
  change wordRender P T B C E D (packet s r U (look w i)) ≠ wordRender P T B C E D (packet s r U (look w j))
  rcases diff with h|h
  · intro eq
    apply h
    have f (v : N M) : lo (wordRender P T B C E D (packet s r U v)) = lo v := by
      simpa only [packet,IU4101RenderedRestrictionWords.datum,hi_cp] using
        (word_render_read P T B C E D (packet s r U v)).1
    exact (f _).symm.trans ((congrArg lo eq).trans (f _))
  · obtain ⟨ai,bi,d⟩ := first_split_read h
    obtain ⟨k,ku,ke⟩ := tests_for_pair P T B C E D s r w hi hj
    have a := real_split_witness diagram tw lad ha dx sa ra sr pZ d
    refine rendered_word_split sa ra sr ai bi (a.imp id (fun w' => ?_))
    exact ⟨k,ku,ke.symm ▸ w'⟩

end IU4101UpperWordRoster
