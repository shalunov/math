import IU4101LimitMarkerDigits

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitRungClasses IU4101LimitSemanticSplice IU4101SemanticSuccessor IU4101UniformRankEquations
open IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4101LimitLocation IU4101LimitMarkerDigits
open IU4102.Native Classical
noncomputable section
namespace IU4101LimitActualDigits
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 43000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def slotAt (P : RawPlan M) (L W D : M.obj) (r a j : N M) :=
  let u := rank P.I r
  asN M (address L W u (rawPath u D a) j)

theorem slot_at_code (P : RawPlan M) (L W : M.obj) {D : Γ → M.obj} {r a j : Γ → N M}
    (dD : V A D) (dr : Num A r) (da : Num A a) (dj : Num A j) :
    Num A (fun x => slotAt P L W (D x) (r x) (a x) (j x)) := by
  let rr := rank_code (V.const P.I) dr
  let dp := (dD.rd rr).rd da.v
  exact Num.norm ((word_bank_code W (rung_value_code P L dr dj)).rd (word_code dp dj))

/-- Actual limit class records its real prefix class in the original
    evaluator at the precise native raw address of this ladder slot. -/
def actualDigit (P : RawPlan M) (L W B C E D : M.obj) (r a j : N M) :=
  let s := rungIndex P L r j
  symbolAt P B C E D s (cp (single s) (S (slotAt P L W D r a j)))

theorem actual_digit_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r a j : Γ → N M}
    (dD : V A D) (dr : Num A r) (da : Num A a) (dj : Num A j) :
    V A (fun x => actualDigit P L W B C E (D x) (r x) (a x) (j x)) :=
  let s := rung_index_code P L dr dj
  symbol_at_code P B C E dD s ((single_code s).cp (slot_at_code P L W dD dr da dj).s)

theorem actual_is_root {P : RawPlan M} {B C E D : M.obj} {s : N M} (hs : active P s) (j : N M) :
    symbolAt P B C E D s (cp (single s) (S j)) = ActualRoot P B C E D s j := by
  rw [from_valid (single_legal hs)]
  simp only [ActualRoot,leafValue,sn,pred_s,origin,single_read]
  simp

theorem digit_is_root {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (a j : N M) :
    actualDigit P L W B C E D r a j =
      ActualRoot P B C E D (rungIndex P L r j) (slotAt P L W D r a j) :=
  actual_is_root (rung_actual ha lad diagram ar lr j).2.1 _

theorem actual_root_eq {P : RawPlan M} {B C E D : M.obj} {s l k : N M} :
    ActualRoot P B C E D s l = ActualRoot P B C E D s k ↔
      classAt C E (rank P.I s) (evaluated B (rank P.I s) D l) =
        classAt C E (rank P.I s) (evaluated B (rank P.I s) D k) := by
  simp only [ActualRoot,IU4101ParentedValueBank.ordered_eq,true_and]

theorem actual_coordinate_eq {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (a b j : N M) :
    actualDigit P L W B C E D r a j = actualDigit P L W B C E D r b j ↔
    coordinate (actualRungs L C E B (rank P.I r)) L W (rank P.I r) D a j =
      coordinate (actualRungs L C E B (rank P.I r)) L W (rank P.I r) D b j := by
  rw [digit_is_root ha lad diagram ar lr,digit_is_root ha lad diagram ar lr,actual_root_eq,
    (rung_actual ha lad diagram ar lr j).2.2]
  rfl

/-- The actual prefix-word stream is the complete code of a genuine
    limit actual letter. Equality here is exact in the same original
    E-row and every original rung; no new enumerator is assumed. -/
theorem actual_stream_reflects {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) {D : M.obj} (dx : M.mem D P.X)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (a b : N M) :
    (∀ j, actualDigit P L W B C E D r a j = actualDigit P L W B C E D r b j) ↔
      ActualRoot P B C E D r a = ActualRoot P B C E D r b := by
  let u := rank P.I r
  have ua := active_mem ar
  let c := actualRungs L C E B u
  let bank := diagram.toFixedBank
  obtain ⟨J,vJ⟩ := IU4103.total bank.family dx
  have e := ((bank.eval _ _).mp vJ).2
  obtain ⟨f,vf⟩ := IU4103.total e.1 ua
  have comp := actual_coded_limit_compare diagram tw lad ha ua lr vJ vJ vf vf a b
  have ev (a : N M) : evaluated B u D a = read M f a.v := by
    unfold evaluated
    rw [read_old bank.family vJ,read_old e.1 vf]
  have raw : (limitBank c L W u).value D a = (limitBank c L W u).value D b ↔ Eqv B E u D a b := by
    unfold Eqv
    rw [ev,ev]
    exact comp.symm
  rw [actual_root_eq,class_eqv diagram tw lad ha ua dx,←raw]
  let ax := interpretation_spec c L W u D a
  let bx := interpretation_spec c L W u D b
  constructor
  · intro point
    apply IU311Internal.On.ext ax.1 bx.1
    intro i iw
    let n : N M := ⟨i,iw⟩
    change read M (interpretation c L W u D a) n.v = read M (interpretation c L W u D b) n.v
    rw [ax.2 n,bx.2 n]
    exact (actual_coordinate_eq ha lad diagram ar lr a b n).mp (point n)
  · intro fixed j
    apply (actual_coordinate_eq ha lad diagram ar lr a b j).mpr
    exact (ax.2 j).symm.trans ((congrArg (fun g => read M g j.v) fixed).trans (bx.2 j))

theorem actual_letter_stream {P : RawPlan M} {L C E W B D : M.obj} (r a : N M) :
    ∃ F, IU4102.fam F (IU4102.el M.omega) ∧
      ∀ j : N M, read M F j.v = actualDigit P L W B C E D r a j ∧
        M.mem (read M F j.v) (Alphabet P B C E D (rungIndex P L r j)) := by
  let d := actual_digit_code P L W B C E (V.const D) (Num.const r) (Num.const a) (Num.norm (V.root M))
  obtain ⟨F,gF,eF⟩ := graph_exact M.omega (P:=fun _ => True) d (fun _ _ => trivial)
  refine ⟨F,gF,fun j => ?_⟩
  have val := (eF j.v (actualDigit P L W B C E D r a j)).mpr ⟨j.ok,by rw [asN_v]⟩
  rw [read_old gF val]
  exact ⟨rfl,(alphabet_members P B C E D _ _).mpr ⟨_,rfl⟩⟩

end IU4101LimitActualDigits
