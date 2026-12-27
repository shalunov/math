import IU4101PhysicalPacketRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101LimitEndpointPlacement
open IU4101PhysicalPacketRoster IU4101PhysicalCandidate IU4101LimitActualPath IU4101LimitFreeBranch
open IU4101OrdinalWords IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalFreeze IU4101SingleTreeDock
open IU4101RenderedRestrictionWords IU4101PhysicalLabelWord IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalLimitPacket
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def padDigit (pref : N M) (j : N M) := if j < lo pref then look pref j else 0
def pad (pref : N M) := graphSet M.omega (fun i => (padDigit pref (asN M i)).v)

theorem pad_digit_code {p j : Γ → N M} (dp : Num A p) (dj : Num A j) :
    Num A (fun x => padDigit (p x) (j x)) :=
  Num.cond (dj.lt dp.lo) (dp.look dj) (Num.const 0)

theorem pad_code {p : Γ → N M} (dp : Num A p) :
    V A (fun x => pad (p x)) :=
  graphSet_code (V.const _) (pad_digit_code dp.up (Num.norm (V.last A))).v

theorem pad_spec (pref : N M) :
    IU4103.maps (pad pref) M.omega M.omega ∧
    ∀ j : N M, read M (pad pref) j.v = (padDigit pref j).v := by
  obtain ⟨g,e⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (pad_digit_code (Num.const pref) (Num.norm (V.root M))).v (fun j _ => (padDigit pref (asN M j)).ok)
  refine ⟨g,fun j => read_old g ((e j.v _).mpr ⟨j.ok,?_⟩)⟩
  rw [asN_v]

def oldPackets (P : RawPlan M) (L B C E D : M.obj) (r pref : N M) :=
  tab (lo pref) (fun j => along P L B C E D (pad pref) r (S j))

theorem old_packets_code (P : RawPlan M) (L B C E : M.obj) {D : Γ → M.obj}
    {r pref : Γ → N M} (dD : V A D) (dr : Num A r) (dp : Num A pref) :
    Num A (fun x => oldPackets P L B C E (D x) (r x) (pref x)) :=
  dp.lo.tab (along_code P L B C E dD.up (pad_code dp.up) dr.up (Num.norm (V.last A)).s)

theorem old_packet_read (P : RawPlan M) (L B C E D : M.obj) (r pref : N M) {j : N M} (h : j < lo pref) :
    look (oldPackets P L B C E D r pref) j = along P L B C E D (pad pref) r (S j) :=
  look_tab (a:=fun j => along P L B C E D (pad pref) r (S j))
    (graph_exists (along_code P L B C E (V.const D) (V.const (pad pref)) (Num.const r)
      (Num.norm (V.root M)).s)) h

def limitLine (P : RawPlan M) (L W B C E D : M.obj) (r pref m free : N M) :=
  let bank := oldPackets P L B C E D r pref
  extendLine P L W B C E D r (lo pref) m (lo free)
    (oldPrefixGraph P B C E D bank) (wordAt P B C E D r free)

theorem limit_line_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r pref m free : Γ → N M} (dD : V A D)
    (dr : Num A r) (dp : Num A pref) (dm : Num A m) (dv : Num A free) :
    V A (fun x => limitLine P L W B C E (D x) (r x) (pref x) (m x) (free x)) := by
  let bank := old_packets_code P L B C E dD dr dp
  have prop : V A (fun x => oldPrefixGraph P B C E (D x) (oldPackets P L B C E (D x) (r x) (pref x))) :=
    IU311Internal.vTab bank.lo.v (realize_code P B C E dD.up
      (bank.up.look (Num.norm (V.last A))))
  unfold limitLine extendLine
  exact IU311Internal.vTab (V.const M.omega)
    (line_code P L W B C E dD.up prop.up (word_at_code P B C E dD dr dv).up dr.up dp.lo.up dm.up dv.lo.up
      (Num.norm (V.last A)))

def branch (P : RawPlan M) (L W B C E D : M.obj) (r pref m free : N M) :=
  physicalPath P L B C E D (limitLine P L W B C E D r pref m free) (pad pref) r (lo pref)

theorem branch_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r pref m free : Γ → N M} (dD : V A D)
    (dr : Num A r) (dp : Num A pref) (dm : Num A m) (dv : Num A free) :
    V A (fun x => branch P L W B C E (D x) (r x) (pref x) (m x) (free x)) :=
  physical_path_code P L B C E dD (limit_line_code P L W B C E dD dr dp dm dv) (pad_code dp) dr dp.lo

def view (P : RawPlan M) (L B C E D : M.obj) (r pref m free : N M) :=
  let bank := oldPackets P L B C E D r pref
  cp (cp m (endpointLabelBody bank free)) (endpointWord P L r bank free)

/-- At every actual allocated limit, the branch with arbitrary old
physical prefix, fresh start numeral and actual free word is a real
model-internal omega path. Its old typed packet prefix is computed
from the original physical digits, not supplied as an agreement
hypothesis, and every new original child record is read exactly. -/
theorem actual_canonical_branch {P : RawPlan M} {L W B C E D z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (pref m free : N M) :
    let v := branch P L W B C E D r pref m free
    IU4103.maps v M.omega M.omega ∧
      (∀ j : N M, j < lo pref → read M v j.v = (look pref j).v) ∧
      (∀ j : N M, let q := rungIndex P L r j
        rankedRecord P B C E D (beforeRank P q) q (asN M (read M v j.v)) =
          read M (limitLine P L W B C E D r pref m free) j.v) ∧
      ∀ j : N M, Parent P.a L W P.I (slot P L W r v (S j)) (slot P L W r v j) := by
  let bank := oldPackets P L B C E D r pref
  let old := oldPrefixGraph P B C E D bank
  let v := wordAt P B C E D r free
  let pad' := pad pref
  let f := limitLine P L W B C E D r pref m free
  have len : lo bank = lo pref := lo_tab _ _
  have typed (j : N M) (h : lo pref ≤ j) :
      LogicalRecord P B C E D (beforeRank P (rungIndex P L r j)) (rungIndex P L r j) (read M f j.v) := by
    change LogicalRecord P B C E D (beforeRank P (rungIndex P L r j)) (rungIndex P L r j)
      (read M (extendLine P L W B C E D r (lo pref) m (lo free) old v) j.v)
    rw [(extend_line_spec P L W B C E D r (lo pref) m (lo free) old v).2 j,line,ite_eq_right (nlt h)]
    exact fresh_record_valid P L W B C E D r (lo pref) m (lo free) v j (beforeRank P (rungIndex P L r j))
  have agree (j : N M) (hj : j < lo pref) :
      rankedRecord P B C E D (beforeRank P (rungIndex P L r j)) (rungIndex P L r j) (oldDigit pad' j) =
        read M f j.v := by
    change _ = read M (extendLine P L W B C E D r (lo pref) m (lo free) old v) j.v
    rw [(extend_line_spec P L W B C E D r (lo pref) m (lo free) old v).2 j,line,ite_eq_left hj]
    rw [(old_prefix_read P B C E D bank).2 j (len.symm ▸ hj)]
    rw [old_packet_read P L B C E D r pref hj]
    exact (along_exact P L B C E D pad' r j).2.2.1.symm
  obtain ⟨g,read,records,parent⟩ := actual_path_from_line trees zz allocated ar lr (lo pref)
    (pad_spec pref).1 typed agree
  refine ⟨g,fun j hj => ?_,fun j => (records j).2,parent⟩
  exact (read j hj).trans ((pad_spec pref).2 j |>.trans (congrArg N.v (ite_eq_left hj)))

end IU4101CanonicalLimitPacket
