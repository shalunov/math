import IU4101PhysicalEdgeRows
import IU4101BottomPhysicalPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomRecords IU4101BottomWords IU4101BottomBoard IU4101OrdinalAlphabet
open IU4101ActualRankQueries IU4101MarkerSpine IU4101LookupBank IU4101InternalEnumeration IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalBottomBank
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def First (Pool z D : M.obj) (t : N M) :=
  ∀ j : N M, j < t → outputAt Pool z D j ≠ outputAt Pool z D t

theorem first_code {Pool z D : Γ → M.obj} {t : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (dt : Num A t) :
    IU823FO.D A (fun x => First (Pool x) (z x) (D x) (t x)) := by
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dt.up).imp (((output_at_code p.up dz.up dD.up j).eq
    (output_at_code p dz dD dt).up).neg)

def firstIndices (Pool z D : M.obj) :=
  IU311Internal.cut M M.omega (fun t => First Pool z D (asN M t))

theorem first_indices_code {Pool z D : Γ → M.obj} (p : V A Pool) (dz : V A z) (dD : V A D) :
    V A (fun x => firstIndices (Pool x) (z x) (D x)) :=
  IU311Internal.vCut (V.const _) (first_code p.up dz.up dD.up (Num.norm (V.last A)))

theorem first_indices_read (Pool z D : M.obj) (t : N M) :
    M.mem t.v (firstIndices Pool z D) ↔ First Pool z D t := by
  have h := IU311Internal.mem_cut M.omega
    (first_code (V.const Pool) (V.const z) (V.const D) (Num.norm (V.root M))) t.v
  rwa [asN_v,and_iff_right t.ok] at h

theorem retained_occurrence {Pool z D q : M.obj} (h : PrintedRecord Pool z D q) :
    ∃ t : N M, M.mem t.v (firstIndices Pool z D) ∧ outputAt Pool z D t = q := by
  obtain ⟨i,eq⟩ := (output_range Pool z D q).mpr h
  have ex : ∃ i : N M, q = outputAt Pool z D i := ⟨i,eq.trans ((output_stream_spec Pool z D).2 i)⟩
  obtain ⟨k,e,min⟩ := TraceP.least_exists
    ((V.const q).eq (output_at_code (V.const Pool) (V.const z) (V.const D) (Num.norm (V.root M)))) ex
  exact ⟨k,(first_indices_read Pool z D k).mpr (fun j h he => min j h (e.trans he.symm)),e.symm⟩

theorem output_scalar {Pool K z D : M.obj} (raw : IU311Internal.Raw M Pool K)
    {a b : N M} (e : outputAt Pool z D a = outputAt Pool z D b) : lo a = lo b :=
  (payload_readback raw (word_at_is_word z D (hi a)).1 (word_at_is_word z D (hi b)).1 e).1

theorem first_indices_unbounded {Pool K z D : M.obj} (raw : IU311Internal.Raw M Pool K) :
    IU4101InternalEnumeration.Unbounded (firstIndices Pool z D) := by
  intro n
  let j := S (stack (M:=M) lo n)
  let v := cp j (cp 0 0)
  let q := outputAt Pool z D v
  have pq : PrintedRecord Pool z D q := (output_range Pool z D q).mp ⟨v,((output_stream_spec Pool z D).2 v).symm⟩
  obtain ⟨k,b,eq⟩ := retained_occurrence pq
  have str : lo k = j := (output_scalar raw eq).trans (lo_cp _ _)
  refine ⟨k,?_,b⟩
  rcases IU823FO.total n k with l|lt
  · exact l
  · have h := stack_traces_bound (f:=lo) (graph_exists (Num.norm (V.root M)).lo) lt
    rw [str] at h
    exact (nlt h (next _)).elim

def codeAt (Pool z D : M.obj) (i : N M) :=
  enum (firstIndices Pool z D) i

theorem code_at_code {Pool z D : Γ → M.obj} {i : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (di : Num A i) :
    Num A (fun x => codeAt (Pool x) (z x) (D x) (i x)) :=
  enum_code (first_indices_code p dz dD) di

def valueAt (Pool z D : M.obj) (i : N M) :=
  outputAt Pool z D (codeAt Pool z D i)

theorem value_at_code {Pool z D : Γ → M.obj} {i : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (di : Num A i) :
    V A (fun x => valueAt (Pool x) (z x) (D x) (i x)) :=
  output_at_code p dz dD (code_at_code p dz dD di)

theorem exact_values {Pool K z D : M.obj} (raw : IU311Internal.Raw M Pool K) :
    (∀ i j : N M, valueAt Pool z D i = valueAt Pool z D j → i = j) ∧
    ∀ q, (∃ i : N M, valueAt Pool z D i = q) ↔ PrintedRecord Pool z D q := by
  have u := first_indices_unbounded (z:=z) (D:=D) raw
  have first (i : N M) : First Pool z D (codeAt Pool z D i) :=
    (first_indices_read Pool z D _).mp (enum_mem u i)
  refine ⟨?_,fun q => ⟨?_,?_⟩⟩
  · intro i j e
    let a := codeAt Pool z D i
    let b := codeAt Pool z D j
    have ab : a = b := by
      rcases IU823FO.total a b with (h|lt)|gt
      · exact h
      · exact ((first j) a lt e).elim
      · exact ((first i) b gt e.symm).elim
    exact enum_injective u ab
  · rintro ⟨i,h⟩
    exact (output_range Pool z D q).mp ⟨codeAt Pool z D i,h.symm.trans ((output_stream_spec Pool z D).2 _).symm⟩
  · intro h
    obtain ⟨k,km,e⟩ := retained_occurrence h
    obtain ⟨j,jh⟩ := enum_onto u km
    exact ⟨j,by unfold valueAt codeAt; rw [jh,e]⟩

def bottomView (Pool z D : M.obj) (r i : N M) :=
  let q := codeAt Pool z D i
  let word := hi q
  cp (cp (lo q) (lo word)) (tab (lo word) (fun j => cp (single r) (look word j)))

theorem bottom_view_code {Pool z D : Γ → M.obj} {r i : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (dr : Num A r) (di : Num A i) :
    Num A (fun x => bottomView (Pool x) (z x) (D x) (r x) (i x)) := by
  let q := code_at_code p dz dD di
  let j := Num.norm (V.last A)
  exact (q.lo.cp q.hi.lo).cp (q.hi.lo.tab ((single_code dr).up.cp (q.hi.up.look j)))

/-- True first-occurrence numbering of every actual bottom output,
retaining exact bottom label and original alphabet name order for
the successor lookup. It is independent of a subsequent Core
matching and includes the reserved empty inputs. -/
theorem bottom_view_exact {P : RawPlan M} {Pool K D : M.obj}
    (raw : IU311Internal.Raw M Pool K) (r i : N M) :
    let z := rank P.I r
    let q := codeAt Pool z D i
    let view := bottomView Pool z D r i
    PrintedRecord Pool z D (valueAt Pool z D i) ∧
    lo view = cp (lo q) (lo (hi q)) ∧
    lo (hi view) = lo (hi q) ∧
    ∀ j : N M, j < lo (hi q) → look (hi view) j = cp (single r) (look (hi q) j) := by
  dsimp only
  refine ⟨(exact_values raw).2 _ |>.mp ⟨i,rfl⟩,?_,?_,?_⟩
  · rw [bottomView,lo_cp]
  · rw [bottomView,hi_cp,lo_tab]
  · intro j hj
    rw [bottomView,hi_cp]
    exact look_tab (a:=fun k => cp (single r) (look (hi (codeAt Pool (rank P.I r) D i)) k))
      (graph_exists ((Num.const (single r)).cp ((Num.const (hi (codeAt Pool (rank P.I r) D i))).look
        (Num.norm (V.root M))))) hj


def boardValue (Pool z D : M.obj) (j : N M) :=
  if j = 0 then (tape (fun _ : N M => 0)).v else valueAt Pool z D (pred j)

theorem board_value_code {Pool z D : Γ → M.obj} {j : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (dj : Num A j) :
    V A (fun x => boardValue (Pool x) (z x) (D x) (j x)) :=
  V.ite (dj.eq (Num.const 0)) (V.const _) (value_at_code p dz dD dj.pred)

def canonicalBoard (Pool z D : M.obj) :=
  IU311Internal.tab M M.omega (fun i => boardValue Pool z D (asN M i))

theorem canonical_board_code {Pool z D : Γ → M.obj}
    (p : V A Pool) (dz : V A z) (dD : V A D) :
    V A (fun x => canonicalBoard (Pool x) (z x) (D x)) :=
  IU311Internal.vTab (V.const _) (board_value_code p.up dz.up dD.up (Num.norm (V.last A)))

theorem canonical_board_exact {Pool K z D : M.obj} (raw : IU311Internal.Raw M Pool K) :
    IU311Internal.ArrayOn M M.omega (canonicalBoard Pool z D) ∧
    ∀ i : N M, read M (canonicalBoard Pool z D) (S i).v = valueAt Pool z D i := by
  obtain ⟨g,ev⟩ := IU311Internal.tab_spec M.omega
    (board_value_code (V.const Pool) (V.const z) (V.const D) (Num.norm (V.root M)))
  have rd (j : N M) : read M (canonicalBoard Pool z D) j.v = boardValue Pool z D j := by
    unfold canonicalBoard
    have h := ev j.v j.ok
    rwa [asN_v j] at h
  refine ⟨⟨g,?_⟩,fun i => ?_⟩
  · intro i iw
    let j : N M := ⟨i,iw⟩
    rw [rd j]
    unfold boardValue
    split
    · exact M.power_spec _ _ |>.mpr (tape (fun _ : N M => 0)).sub
    · exact payload_real raw _ _ _
  · rw [rd,boardValue,ite_eq_right (sn i),pred_s]

def zeroPayload (Pool z D : M.obj) := bottomRoster (canonicalBoard Pool z D)

theorem zero_payload_code {Pool z D : Γ → M.obj} (p : V A Pool) (dz : V A z) (dD : V A D) :
    V A (fun x => zeroPayload (Pool x) (z x) (D x)) :=
  bottom_roster_code (canonical_board_code p dz dD)

def viewRow (Pool z D : M.obj) (r : N M) :=
  graphSet M.omega (fun j => (bottomView Pool z D r (asN M j)).v)

theorem view_row_code {Pool z D : Γ → M.obj} {r : Γ → N M}
    (p : V A Pool) (dz : V A z) (dD : V A D) (dr : Num A r) :
    V A (fun x => viewRow (Pool x) (z x) (D x) (r x)) :=
  graphSet_code (V.const _) (bottom_view_code p.up dz.up dD.up dr.up (Num.norm (V.last A))).v

/-- Fixed first-occurrence bottom payloads as genuine original zero
raw row plus the same-index label/word array consumed by the
successor table. All original empty reserved records are retained
in the range with unique actual positions. -/
theorem actual_zero_bank {P : RawPlan M} {Pool K D : M.obj} (raw : IU311Internal.Raw M Pool K)
    (r : N M) :
    let z := rank P.I r
    let fb := zeroPayload Pool z D
    let v := viewRow Pool z D r
    ZeroRoster M fb ∧ IU4103.maps v M.omega M.omega ∧
    (∀ j : N M, read M v j.v = (bottomView Pool z D r j).v ∧
      read M fb j.v = bottomDatum (canonicalBoard Pool z D) j ∧
      read M (canonicalBoard Pool z D) (S j).v = valueAt Pool z D j) ∧
    (∀ a, PrintedRecord Pool z D a ↔ ∃ j : N M, read M (canonicalBoard Pool z D) (S j).v = a) := by
  let z := rank P.I r
  let b := canonicalBoard Pool z D
  obtain ⟨_,rd⟩ := canonical_board_exact (z:=z) (D:=D) raw
  have gb := bottom_roster_actual b
  obtain ⟨g,e⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (bottom_view_code (V.const Pool) (V.const z) (V.const D) (Num.const r) (Num.norm (V.root M))).v
    (fun j _ => (bottomView Pool z D r (asN M j)).ok)
  refine ⟨gb.1,g,fun j => ⟨?_,read_old gb.1 (gb.2 j),rd j⟩,fun a => ?_⟩
  · exact read_old g ((e j.v _).mpr ⟨j.ok,by rw [asN_v]⟩)
  · exact ((exact_values raw).2 a).symm.trans (exists_congr (fun j => by rw [rd j]))

end IU4101CanonicalBottomBank
