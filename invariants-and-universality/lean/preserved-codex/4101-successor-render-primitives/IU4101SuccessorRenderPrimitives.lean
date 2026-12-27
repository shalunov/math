import IU4101SuccessorAlphabet
import IU4101FiniteRenderBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload
open IU4101SuccessorDigits IU4101SuccessorDigitBorel IU4101NumericBorel IU4101ActualSuccessorNOR
open IU4101FiniteRenderBorel IU4101FirstAlphabetBorel IU4101CircuitExtension IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorRenderPrimitives
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 65000000
set_option maxRecDepth 16000

/- INPUT packet: lower rank, upper rank, old/alias upper letter, lower letter. -/

def qualify (P : RawPlan M) (B C E D : M.obj) (q : N M) : N M :=
  if Good P q then IU4101SuccessorAlphabet.readName P B C E D (lower q) (upper q)
      (symbolAt P B C E D (upper q) (vertex q))
  else 0

theorem qualify_code (P : RawPlan M) (B C E : M.obj) :
    Internal (qualify P B C E) := fun d q => Num.cond (good_code P q)
      (IU4101SuccessorAlphabet.read_name_code P B C E d q.lo q.hi.lo
        (symbol_at_code P B C E d q.hi.lo q.hi.hi.lo)) (Num.const 0)

def qInput (P : RawPlan M) (z : N M) :=
  cp (upper (lo z)) (cp (vertex (lo z)) (IU4101SuccessorAlphabet.oldName P (lower (lo z)) (upper (lo z)) (hi z)))

theorem q_input_code (P : RawPlan M) : MapCode (qInput P) :=
  fun d => d.lo.hi.lo.cp (d.lo.hi.hi.lo.cp
    (IU4101SuccessorAlphabet.old_name_code P d.lo.lo d.lo.hi.lo d.hi))

theorem qualify_graph {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (qualify P B C₀ E) := by
  let same := (alphabet_eq_borel basis diagram tw lad ha).pull (q_input_code P)
  have earlier : NumRel (fun z z' : N M => lo z' = lo z ∧ hi z' < hi z) :=
    fun d e => (e.lo.eq d.lo).and (e.hi.lt d.hi)
  let nom := same.and (same.no_witness (Rel:=fun z z' : N M => lo z' = lo z ∧ hi z' < hi z) earlier)
  let ok := Presented.static P basis (B:=fun z => Good P (lo z)) (fun d => good_code P d.lo)
  let bad := Presented.static P basis (B:=fun z => ¬ Good P (lo z) ∧ hi z = 0)
    (fun d => (good_code P d.lo).neg.and (d.hi.eq (Num.const 0)))
  refine ((ok.and nom).or bad).congr (fun D _ z => ?_)
  by_cases g : Good P (lo z)
  · unfold qualify
    rw [show (if Good P (lo z) then _ else 0) =
      IU4101SuccessorAlphabet.readName P B C₀ E D (lower (lo z)) (upper (lo z))
        (symbolAt P B C₀ E D (upper (lo z)) (vertex (lo z))) from ite_eq_left g]
    have test (n : N M) :
        AlphabetEq P B C₀ E D (qInput P (cp (lo z) n)) ↔
          symbolAt P B C₀ E D (upper (lo z)) (vertex (lo z)) =
            IU4101SuccessorAlphabet.letter P B C₀ E D (lower (lo z)) (upper (lo z)) n := by
      simp only [qInput,AlphabetEq,IU4101SuccessorAlphabet.letter,lo_cp,hi_cp,g.2.1,true_and]
    have test' : AlphabetEq P B C₀ E D (qInput P z) ↔
          symbolAt P B C₀ E D (upper (lo z)) (vertex (lo z)) =
            IU4101SuccessorAlphabet.letter P B C₀ E D (lower (lo z)) (upper (lo z)) (hi z) := by
      simp only [qInput,AlphabetEq,IU4101SuccessorAlphabet.letter,lo_cp,hi_cp,g.2.1,true_and]
    have bounded : M.mem (symbolAt P B C₀ E D (upper (lo z)) (vertex (lo z)))
        (Alphabet P B C₀ E D (upper (lo z))) := (alphabet_members P B C₀ E D _ _).mpr ⟨_,rfl⟩
    have least := IU4101SuccessorAlphabet.read_name_least g.1 g.2.1 g.2.2 bounded
    simp only [g,true_and,not_true_eq_false,false_and,or_false,test']
    constructor
    · intro h
      have other : TraceP.Least (fun q => symbolAt P B C₀ E D (upper (lo z)) (vertex (lo z)) =
          IU4101SuccessorAlphabet.letter P B C₀ E D (lower (lo z)) (upper (lo z)) q) (hi z) := by
        refine ⟨h.1,fun n nz eq => h.2 ⟨cp (lo z) n,?_,(test n).mpr eq⟩⟩
        exact ⟨lo_cp _ _,by simpa only [hi_cp] using nz⟩
      exact anti (TraceP.Least.le other least.1) (TraceP.Least.le least other.1)
    · intro h
      refine ⟨h.symm ▸ least.1,?_⟩
      rintro ⟨y,⟨e,lt⟩,a⟩
      have lt' := h ▸ lt
      apply least.2 _ lt'
      simpa only [qInput,AlphabetEq,IU4101SuccessorAlphabet.letter,e,lo_cp,hi_cp,g.2.1,true_and] using a
  · simp [g,qualify]

def eval (P : RawPlan M) (T B C E D : M.obj) (q : N M) : N M :=
  if Good P q then IU4101SuccessorAlphabet.rho P B C E D (plane P T (upper q))
    (lower q) (upper q) (vertex q) (symbolAt P B C E D (lower q) (name q))
  else 0

theorem eval_code (P : RawPlan M) (T B C E : M.obj) : Internal (eval P T B C E) := fun d q =>
  Num.cond (good_code P q) (IU4101SuccessorAlphabet.rho_code P B C E d (plane_code P T q.hi.lo)
    (symbol_at_code P B C E d q.lo q.hi.hi.hi) q.lo q.hi.lo q.hi.hi.lo) (Num.const 0)

def evalActual (P : RawPlan M) (T B C E D : M.obj) (q : N M) : N M :=
  if Good P q then actualRho P B C E D (plane P T (upper q)) (lower q) (upper q)
    (hi (vertex q)) (symbolAt P B C E D (lower q) (name q))
  else 0

theorem eval_actual_graph {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (evalActual P T B C₀ E) := by
  let w (z : N M) := cp (cp (lower (lo z)) (cp (upper (lo z))
    (cp (hi (vertex (lo z))) (name (lo z))))) (hi z)
  have wc : MapCode w := fun d => (d.lo.lo.cp (d.lo.hi.lo.cp
    (d.lo.hi.hi.lo.hi.cp d.lo.hi.hi.hi))).cp d.hi
  let off := Presented.static P basis (B:=fun z => ¬Good P (lo z) ∧ hi z = 0)
    (fun d => (good_code P d.lo).neg.and (d.hi.eq (Num.const 0)))
  refine (((actual_rho_borel basis diagram tw lad ha).pull wc).or off).congr (fun D _ z => ?_)
  simp only [w,ValueTest,Good,lower,upper,vertex,name,lo_cp,hi_cp]
  change (Good P (lo z) ∧ _) ∨ (¬ Good P (lo z) ∧ hi z = 0) ↔ hi z = evalActual P T B C₀ E D (lo z)
  by_cases g : Good P (lo z) <;> simp [evalActual,g,eq_comm,lower,upper,vertex,name]

def evalMarker (P : RawPlan M) (B C E D : M.obj) (q : N M) : N M :=
  if Good P q ∧ symbolAt P B C E D (lower q) (name q) =
      symbolAt P B C E D (lower q) (hi (vertex q)) then 1 else 0

theorem eval_marker_graph {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (evalMarker P B C₀ E) := by
  let w (z : N M) := cp (lower z) (cp (name z) (hi (vertex z)))
  have wc : MapCode w := fun d => d.lo.cp (d.hi.hi.hi.cp d.hi.hi.lo.hi)
  let g := (Presented.static P basis (good_code P)).and ((alphabet_eq_borel basis diagram tw lad ha).pull wc)
  have h : Presented R P.X (fun D q => Good P q ∧ symbolAt P B C₀ E D (lower q) (name q) =
      symbolAt P B C₀ E D (lower q) (hi (vertex q))) :=
    g.congr (fun D _ q => by simp only [w,AlphabetEq,lo_cp,hi_cp]; exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,t.1.1,t.2⟩⟩)
  refine (Graph.ite P h (static P basis (f:=fun _ => (1 : N M)) (fun _ => Num.const 1))
    (static P basis (f:=fun _ => (0 : N M)) (fun _ => Num.const 0))).congr (fun D _ q => ?_)
  by_cases t : Good P (lo q) ∧ symbolAt P B C₀ E D (lower (lo q)) (name (lo q)) =
    symbolAt P B C₀ E D (lower (lo q)) (hi (vertex (lo q))) <;> simp [evalMarker,t]

theorem eval_graph {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (eval P T B C₀ E) := by
  let z := Presented.static P basis (B:=fun q => lo (vertex q) = 0) (fun q => q.hi.hi.lo.lo.eq (Num.const 0))
  let o := Presented.static P basis (B:=fun q => lo (vertex q) = 1) (fun q => q.hi.hi.lo.lo.eq (Num.const 1))
  let ga := eval_actual_graph basis diagram tw lad ha
  let gm := eval_marker_graph basis diagram tw lad ha
  let re := Graph.ite P z (static P basis (f:=fun _ => (0 : N M)) (fun _ => Num.const 0)) (Graph.ite P o ga gm)
  exact re.congr (fun D _ q => by
    let x := lo q
    change hi q = (if lo (vertex x) = 0 then 0 else if lo (vertex x) = 1 then _ else _) ↔ _
    by_cases g : Good P x
    · simp [eval,evalActual,evalMarker,IU4101SuccessorAlphabet.rho,x] at g ⊢
      simp [g]
    · simp_all [eval,evalActual,evalMarker,x])

end IU4101SuccessorRenderPrimitives
