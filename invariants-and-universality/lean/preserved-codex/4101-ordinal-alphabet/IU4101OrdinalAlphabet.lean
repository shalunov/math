import IU4101MarkerSpine

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawCoordinates IU4101RawPayload IU4101NumericBorel IU4101ActualRankQueries
open IU4101UniformRankEquations IU4101LimitRungClasses IU4101LimitSlotBorel IU4101MarkerSpine
open IU4101AllRankNOR IU4101CircuitExtension IU4102.Native Classical
noncomputable section
namespace IU4101OrdinalAlphabet
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 39000000
set_option maxRecDepth 13000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def defaultName (r : N M) := cp (single r) 0

def normName (P : RawPlan M) (r a : N M) :=
  if Legal P r (lo a) then a else defaultName r

theorem norm_name_code (P : RawPlan M) {r a : Γ → N M} (dr : Num A r) (da : Num A a) :
    Num A (fun t => normName P (r t) (a t)) :=
  Num.cond (legal_code P dr da.lo) da ((single_code dr).cp (Num.const 0))

theorem normalized_legal {P : RawPlan M} {r : N M} (ok : active P r) (a : N M) :
    Legal P r (lo (normName P r a)) := by
  unfold normName defaultName
  split
  · assumption
  · rw [lo_cp]
    exact single_legal ok

/-- The whole genealogy is retained as an actual internally finite
    graph with its length. We erase only numerical packing duplicates,
    never the original owner rank or a nested marker's history. -/
def pathValue (w : N M) := M.ordered (lo w).v (numericWord w)

theorem path_value_code {w : Γ → N M} (dw : Num A w) : V A (fun t => pathValue (w t)) :=
  dw.lo.v.ord (numeric_word_code dw)

def leafValue (P : RawPlan M) (B C E D : M.obj) (w k : N M) :=
  if k = 0 then M.ordered (0 : N M).v M.empty else
    M.ordered (1 : N M).v
      (classAt C E (rank P.I (origin w)) (evaluated B (rank P.I (origin w)) D (pred k)))

theorem leaf_value_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {w k : Γ → N M}
    (dD : V A D) (dw : Num A w) (dk : Num A k) :
    V A (fun t => leafValue P B C E (D t) (w t) (k t)) := by
  let r := rank_code (V.const P.I) (dw.look (Num.const 0))
  exact V.ite (dk.eq (Num.const 0)) (V.const _)
    ((Num.const (1 : N M)).v.ord (class_at_code C E r (evaluated_code B r dD dk.pred)))

def fromName (P : RawPlan M) (B C E D : M.obj) (a : N M) :=
  M.ordered (pathValue (lo a)) (leafValue P B C E D (lo a) (hi a))

def symbolAt (P : RawPlan M) (B C E D : M.obj) (r a : N M) :=
  fromName P B C E D (normName P r a)

theorem symbol_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r a : Γ → N M}
    (dD : V A D) (dr : Num A r) (da : Num A a) :
    V A (fun t => symbolAt P B C E (D t) (r t) (a t)) := by
  let n := norm_name_code P dr da
  exact (path_value_code n.lo).ord (leaf_value_code P B C E dD n.lo n.hi)

theorem from_valid {P : RawPlan M} {r : N M} {B C E D : M.obj} {w : N M}
    (w0 : Legal P r w) (k : N M) :
    symbolAt P B C E D r (cp w k) = M.ordered (pathValue w) (leafValue P B C E D w k) := by
  simp only [symbolAt,normName,lo_cp,w0,ite_eq_left,fromName,hi_cp]

def Alphabet (P : RawPlan M) (B C E D : M.obj) (r : N M) :=
  pick M.empty (fun Y => ∀ y, M.mem y Y ↔ ∃ k : N M, y = symbolAt P B C E D r k)

theorem alphabet_members (P : RawPlan M) (B C E D : M.obj) (r : N M) (y : M.obj) :
    M.mem y (Alphabet P B C E D r) ↔ ∃ a : N M, y = symbolAt P B C E D r a := by
  obtain ⟨Y,h⟩ := IU823FO.replace M.omega
    (symbol_at_code P B C E (V.const D) (Num.const r) (Num.norm (V.root M)))
  have e (y : M.obj) : M.mem y Y ↔ ∃ a : N M, y = symbolAt P B C E D r a := by
    refine (h y).trans ⟨?_,?_⟩
    · rintro ⟨k,kw,ek⟩
      let n : N M := ⟨k,kw⟩
      exact ⟨n,(asN_v n) ▸ ek⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n.v,n.ok,by rw [asN_v]⟩
  unfold Alphabet
  rw [pick_spec e (fun Y' a => M.ext _ _ fun p => (a p).trans (e p).symm)]
  exact e y

theorem alphabet_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r : Γ → N M}
    (dd : V A D) (dr : Num A r) :
    V A (fun t => Alphabet P B C E (D t) (r t)) := by
  unfold Alphabet
  apply V.pick (V.const M.empty)
  apply IU823FO.D.all
  let y := V.last A.up
  let Y := (V.last A).up
  have h : IU823FO.D A.up.up (fun t => ∃ a : N M,
      t.2 = symbolAt P B C E (D t.1.1) (r t.1.1) a) := by
    apply IU823FO.D.exN
    let a := Num.norm (V.last A.up.up)
    exact y.up.eq (symbol_at_code P B C E dd.up.up.up dr.up.up.up a)
  exact (((y.mem Y).imp h).and (h.imp (y.mem Y))).congr (fun _ => iff_def.symm)

def rankIndex (P : RawPlan M) (j : M.obj) := asN M (read M P.I j)

theorem rank_index_code (P : RawPlan M) {j : Γ → M.obj} (dj : V A j) :
    Num A (fun t => rankIndex P (j t)) :=
  Num.norm ((V.const P.I).rd dj)

/-- One actual internally coded bank of countable alphabets on all of
    the original model ordinal, not a meta-level family per cut. -/
theorem actual_alphabet_bank (P : RawPlan M) (B C E D : M.obj) :
    ∃ bank, IU4102.fam bank (IU4102.el P.a) ∧
      ∀ j Y, IU4102.val bank j Y ↔ M.mem j P.a ∧ Y = Alphabet P B C E D (rankIndex P j) :=
  graph_exact P.a (alphabet_code P B C E (V.const D) (rank_index_code P (V.root M))) (fun _ _ => trivial)

theorem rank_index_read {P : RawPlan M} {j : M.obj} {r : N M} (h : IU4102.val P.I j r.v) :
    rankIndex P j = r := by
  unfold rankIndex
  rw [read_old P.index h,asN_v]

theorem dummy_root {P : RawPlan M} {B C E D : M.obj} {r : N M} (hr : active P r) :
    M.mem (M.ordered (pathValue (single r)) (M.ordered (0 : N M).v M.empty))
      (Alphabet P B C E D r) := by
  apply (alphabet_members P B C E D r _).mpr
  exact ⟨cp (single r) 0,by rw [from_valid (single_legal hr)]; simp [leafValue]⟩

theorem actual_root {P : RawPlan M} {B C E D : M.obj} {r : N M} (hr : active P r) (k : N M) :
    M.mem (M.ordered (pathValue (single r))
      (M.ordered (1 : N M).v (classAt C E (rank P.I r) (evaluated B (rank P.I r) D k))))
      (Alphabet P B C E D r) := by
  apply (alphabet_members P B C E D r _).mpr
  refine ⟨cp (single r) (S k),?_⟩
  rw [from_valid (single_legal hr)]
  simp [leafValue,sn,pred_s,origin,single_read]

theorem equal_path_origin {w z : N M} (hw : 0 < lo w) (hz : 0 < lo z)
    (e : pathValue w = pathValue z) : origin w = origin z := by
  have h := (op_inj e).2
  have a := (numeric_word_spec w).2 0 hw
  have b := (numeric_word_spec z).2 0 hz
  rw [h] at a
  exact N.ext (a.symm.trans b)

theorem class_eqv {P : RawPlan M} {L C E Q W T A G K M' B F' S Y p r D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (ra : M.mem r P.a) (dx : M.mem D P.X) (k l : N M) :
    classAt C E r (evaluated B r D k) = classAt C E r (evaluated B r D l) ↔ Eqv B E r D k l := by
  let bank := diagram.toFixedBank
  obtain ⟨J,v⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp v).2
  obtain ⟨f,rf⟩ := IU4103.total ev.1 ra
  have fg := (ev.2 _ _ ra rf).choose_spec.2.1
  have row : IU4102.row C r (evaluated B r D k) := by
    unfold evaluated
    rw [read_old bank.family v,read_old ev.1 rf]
    exact (IU4103.typed fg (legal_read_old fg k.ok)).2
  exact class_at_eq tw lad ha ra row

end IU4101OrdinalAlphabet
