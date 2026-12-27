import IU4101SuccessorRenderPrimitives
import IU4101RenderVectors

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101OrdinalAlphabet
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101NumericBorel
open IU4101FirstAlphabetBorel IU4101FiniteRenderBorel IU4101SuccessorDigitBorel IU4101SuccessorRenderPrimitives
open IU4101SuccessorDigits IU4101RenderVectors IU4101ActualSuccessorNOR IU4102.Native Classical
noncomputable section
namespace IU4101RenderedRestrictionWords
universe u
variable {M : Model.{u}} {R : M.obj}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 17000

/- Packet: lower rank, successor rank, whole test U, an old name or an old word. -/
def sRank (q : N M) := lo q
def rRank (q : N M) := lo (hi q)
def tests (q : N M) := lo (hi (hi q))
def datum (q : N M) := hi (hi (hi q))
def aliasInput (q : N M) := cp (sRank q) (cp (rRank q) (cp (datum q) 0))
theorem alias_input_code : MapCode (aliasInput (M:=M)) :=
  fun q => q.lo.cp (q.hi.lo.cp (q.hi.hi.hi.cp (Num.const 0)))

def letterAlias (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  qualify P B C E D (aliasInput q)

theorem letter_alias_code (P : RawPlan M) (B C E : M.obj) : Internal (letterAlias P B C E) :=
  fun d q => qualify_code P B C E d (alias_input_code q)

def cellInput (P : RawPlan M) (B C E D : M.obj) (z : N M) :=
  let q := lo z
  cp (sRank q) (cp (rRank q) (cp (letterAlias P B C E D q) (look (tests q) (hi z))))

theorem cell_input_code (P : RawPlan M) (B C E : M.obj) : Internal (cellInput P B C E) :=
  fun d z => z.lo.lo.cp (z.lo.hi.lo.cp ((letter_alias_code P B C E d z.lo).cp (z.lo.hi.hi.lo.look z.hi)))

def cell (P : RawPlan M) (T B C E D : M.obj) (z : N M) :=
  eval P T B C E D (cellInput P B C E D z)

theorem cell_code (P : RawPlan M) (T B C E : M.obj) : Internal (cell P T B C E) :=
  fun d z => eval_code P T B C E d (cell_input_code P B C E d z)

def letterRender (P : RawPlan M) (T B C E D : M.obj) (q : N M) :=
  cp (IU4101SuccessorAlphabet.tag (letterAlias P B C E D q))
    (collect (cell P T B C E) D q (lo (tests q)))

theorem letter_render_code (P : RawPlan M) (T B C E : M.obj) : Internal (letterRender P T B C E) :=
  fun d q => (IU4101SuccessorAlphabet.tag_code (letter_alias_code P B C E d q)).cp
    (collect_code (cell_code P T B C E) d q q.hi.hi.lo.lo)

theorem letter_render_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (letterRender P T B C₀ E) := by
  let a := (qualify_graph basis diagram tw lad ha).pull alias_input_code
  let aa := a.pull (g:=lo) (fun d => d.lo)
  let l := static P basis (f:=fun z => cp (sRank (lo z)) (rRank (lo z)))
    (fun d => d.lo.lo.cp d.lo.hi.lo)
  let t := static P basis (f:=fun z => look (tests (lo z)) (hi z)) (fun d => d.lo.hi.hi.lo.look d.hi)
  let re (x : N M) := cp (lo (lo x)) (cp (hi (lo x)) (cp (lo (hi x)) (hi (hi x))))
  let reCode : MapCode re := fun d => d.lo.lo.cp (d.lo.hi.cp (d.hi.lo.cp d.hi.hi))
  have ci : Graph R P.X (cellInput P B C₀ E) :=
    ((Graph.pair P basis l (Graph.pair P basis aa t)).after (static P basis reCode)).congr
      (fun _ _ _ => by simp only [re,lo_cp,hi_cp,cellInput,letterAlias])
  have cg := ci.after (eval_graph basis diagram tw lad ha)
  have vs := collect_graph P basis (cell_code P T B C₀ E) cg (n:=fun x => lo (tests x)) (fun d => d.hi.hi.lo.lo)
  exact Graph.pair P basis (a.after (static P basis IU4101SuccessorAlphabet.tag_code)) vs

theorem alias_owns {P : RawPlan M} {B C E D : M.obj} {q : N M}
    (sa : active P (sRank q)) (ra : active P (rRank q)) (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q))) :
    symbolAt P B C E D (rRank q) (datum q) =
      IU4101SuccessorAlphabet.letter P B C E D (sRank q) (rRank q) (letterAlias P B C E D q) := by
  have g : Good P (aliasInput q) := by
    simpa only [aliasInput,Good,lower,upper,lo_cp,hi_cp] using And.intro sa (And.intro ra sr)
  have e : letterAlias P B C E D q = IU4101SuccessorAlphabet.readName P B C E D (sRank q) (rRank q)
        (symbolAt P B C E D (rRank q) (datum q)) := by
    unfold letterAlias qualify
    simp only [g,↓reduceIte]
    simp only [aliasInput,lower,upper,vertex,lo_cp,hi_cp]
  rw [e]
  exact IU4101SuccessorAlphabet.read_name_exact sa ra sr ((alphabet_members P B C E D _ _).mpr ⟨_,rfl⟩)

/-- Each rendered letter keeps its native kind and every ordered rho
    coordinate on the actual tests, with no replacement of its orbit. -/
theorem letter_render_exact {P : RawPlan M} {T B C E D : M.obj} {q : N M}
    (sa : active P (sRank q)) (ra : active P (rRank q)) (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q))) :
    let a := letterAlias P B C E D q
    let v := letterRender P T B C E D q
    symbolAt P B C E D (rRank q) (datum q) = IU4101SuccessorAlphabet.letter P B C E D (sRank q) (rRank q) a ∧
    lo v = IU4101SuccessorAlphabet.tag a ∧ lo (hi v) = lo (tests q) ∧
    ∀ j : N M, j < lo (tests q) →
      look (hi v) j = IU4101SuccessorAlphabet.rho P B C E D (plane P T (rRank q))
        (sRank q) (rRank q) a (symbolAt P B C E D (sRank q) (look (tests q) j)) := by
  refine ⟨alias_owns sa ra sr,lo_cp _ _,?_,fun j hj => ?_⟩
  · unfold letterRender
    rw [hi_cp,collect_length (cell_code P T B C E)]
  · unfold letterRender
    rw [hi_cp,collect_read (cell_code P T B C E) D q (lo (tests q)) j hj]
    have h : Good P (cellInput P B C E D (cp q j)) := by
      simpa only [cellInput,lo_cp,hi_cp,Good,lower,upper] using And.intro sa (And.intro ra sr)
    unfold cell eval
    simp only [h,↓reduceIte]
    simp only [cellInput,lo_cp,hi_cp,lower,upper,vertex,name]

def letterOf (P : RawPlan M) (T B C E D : M.obj) (z : N M) :=
  let q := lo z
  letterRender P T B C E D (cp (sRank q) (cp (rRank q) (cp (tests q) (look (datum q) (hi z)))))

theorem letter_of_code (P : RawPlan M) (T B C E : M.obj) : Internal (letterOf P T B C E) :=
  fun d z => letter_render_code P T B C E d
    (z.lo.lo.cp (z.lo.hi.lo.cp (z.lo.hi.hi.lo.cp (z.lo.hi.hi.hi.look z.hi))))

def wordRender (P : RawPlan M) (T B C E D : M.obj) (q : N M) :=
  collect (letterOf P T B C E) D q (lo (datum q))

theorem word_render_code (P : RawPlan M) (T B C E : M.obj) : Internal (wordRender P T B C E) :=
  fun d q => collect_code (letter_of_code P T B C E) d q q.hi.hi.hi.lo

theorem word_render_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (wordRender P T B C₀ E) := by
  let w (z : N M) := cp (sRank (lo z)) (cp (rRank (lo z)) (cp (tests (lo z)) (look (datum (lo z)) (hi z))))
  have wc : MapCode w := fun z => z.lo.lo.cp (z.lo.hi.lo.cp (z.lo.hi.hi.lo.cp (z.lo.hi.hi.hi.look z.hi)))
  exact collect_graph P basis (letter_of_code P T B C₀ E) ((letter_render_graph basis diagram tw lad ha).pull wc)
    (fun d => d.hi.hi.hi.lo)

theorem word_render_read (P : RawPlan M) (T B C E D : M.obj) (q : N M) :
    lo (wordRender P T B C E D q) = lo (datum q) ∧
    ∀ i : N M, i < lo (datum q) → look (wordRender P T B C E D q) i =
      letterRender P T B C E D (cp (sRank q) (cp (rRank q) (cp (tests q) (look (datum q) i)))) := by
  refine ⟨collect_length (letter_of_code P T B C E) _ _ _,fun i h => ?_⟩
  simpa only [wordRender,letterOf,lo_cp,hi_cp] using collect_read (letter_of_code P T B C E) D q (lo (datum q)) i h

end IU4101RenderedRestrictionWords
