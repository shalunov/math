import IU4101FreshCanonicalChild
import IU4101CanonicalObservations

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101LimitLocation IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101PhysicalPacketRoster IU4101CanonicalRawPoint IU4101CanonicalObservations
open IU4101FreshCanonicalChild IU4101OrdinalRecordRoster IU4101LimitActualPath IU4101PhysicalChildFiber
open IU4101PhysicalLookupJoin IU4101PhysicalLabelWord IU4101PhysicalInteger IU4101LookupBank
open IU4101MixedPhysicalPlacement IU4101RankLabelledDemands IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRestriction IU4102.Native Classical
noncomputable section
namespace IU4101ActualMixedChild
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 17000

def lowerViews (P : RawPlan M) (Pool L W B C E D i : M.obj) (d : N M) :=
  tab (lo d) (fun k => lowerView P Pool L W B C E D i (look d k))

def upperPackets (P : RawPlan M) (L W B C E D i : M.obj) (d : N M) :=
  tab (lo d) (fun k => allPacket P L W B C E D i (look d k))

theorem lower_views_read (P : RawPlan M) (Pool L W B C E D i : M.obj) (d : N M)
    {k : N M} (hk : k < lo d) :
    look (lowerViews P Pool L W B C E D i d) k = lowerView P Pool L W B C E D i (look d k) :=
  look_tab (a:=fun t => lowerView P Pool L W B C E D i (look d t))
    (graph_exists (lower_view_code P L W B C E (V.const Pool) (V.const D) (V.const i)
      ((Num.const d).look (Num.norm (V.root M))))) hk

theorem upper_packets_read (P : RawPlan M) (L W B C E D i : M.obj) (d : N M)
    {k : N M} (hk : k < lo d) :
    look (upperPackets P L W B C E D i d) k = allPacket P L W B C E D i (look d k) :=
  look_tab (a:=fun t => allPacket P L W B C E D i (look d t))
    (graph_exists (all_packet_code P L W B C E (V.const D) (V.const i)
      ((Num.const d).look (Num.norm (V.root M))))) hk

/-- A physical child in the one original all-rank raw diagram
realizes an arbitrary internally finite mixed signed prescription,
for a genuinely first-occurrence template with visibly separated
indices. Actual old neighbors are selected by rank/slot, not supplied
as unrelated rendered words. No target raw tests or physical matching
are supplied. Finding such a template for arbitrary guard demands is
a separate step. -/
theorem actual_mixed_child {P : RawPlan M} {Pool K L W T B C E D z u a i b p value : M.obj}
    (raw : IU311Internal.Raw M Pool K) {table : Real M} (lookup : UniformLookup table)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (ua : M.mem u P.a) (aa : M.mem a P.a) (ia : M.mem i P.a) (ba : M.mem b P.a)
    (ai : IU4102.succ a i) (ib : IU4102.succ i b)
    {n : N M} (ir : IU4102.rel L u n.v i) (gp : IU4103.maps p n.v M.omega)
    {x : N M} (first : First P B C E D (beforeRank P (rankIndex P i)) (rankIndex P i) x)
    (down up dnBits upBits part bound : N M) :
    let par := if n = 0 then noParent M else parentFrom P (along P L B C E D p (rankIndex P u) n)
    let q := IU4101PhysicalPacketRoster.packet (beforeRank P (rankIndex P i)) (rankIndex P i) par x
    let dl := lowerViews P Pool L W B C E D a down
    let ul := upperPackets P L W B C E D b up
    Separated (physicalDemands P T B C E D q (requests dl ul dnBits upBits)) →
    ∃ scalar digit slot : N M, lo scalar = part ∧ bound < scalar ∧
      slot = slotNumber W i p n digit ∧
      IU4102.val (wordBank W i) (childWord p n digit) slot.v ∧
      allPacket P L W B C E D i slot = vary q scalar ∧
      (∀ j : N M, j < lo down →
        (RawTest (output P Pool L W T B C E D table) i slot.v (look down j).v value ↔
          IU823FO.bool (look dnBits j) = 1)) ∧
      ∀ j : N M, j < lo up →
        (RawTest (output P Pool L W T B C E D table) b (look up j).v slot.v value ↔
          IU823FO.bool (look upBits j) = 1) := by
  let par := if n = 0 then noParent M else parentFrom P (along P L B C E D p (rankIndex P u) n)
  let q := IU4101PhysicalPacketRoster.packet (beforeRank P (rankIndex P i)) (rankIndex P i) par x
  let dl := lowerViews P Pool L W B C E D a down
  let ul := upperPackets P L W B C E D b up
  change Separated (physicalDemands P T B C E D q (requests dl ul dnBits upBits)) → _
  intro sep
  have rb : rankIndex P i ≠ rankIndex P b := by
    intro e
    have ox := congrArg (rank P.I) e
    rw [(rank_index_actual ia).1,(rank_index_actual ba).1] at ox
    exact IU4101.irref P.H _ (ox ▸ IU4103.succMem ib)
  obtain ⟨m,pm,bm,bits⟩ := fixed_physical_lookup lookup T B C E D q _ part bound (rankIndex P i) (rankIndex P b) rb sep
  obtain ⟨d,k,kd,kv,kq⟩ := actual_vary_child trees ua ir gp first m
  refine ⟨m,d,k,pm,bm,kd,kv,kq,?_,?_⟩
  · intro j hj
    have hdl : j < lo dl := by simpa only [dl,lowerViews,lo_tab] using hj
    have h : j < lo (requests dl ul dnBits upBits) :=
      (request_len dl ul dnBits upBits).symm ▸ tll hdl (leP _ _)
    have e := bits j h
    rw [reads_left dl ul dnBits upBits hdl] at e
    let view := lowerView P Pool L W B C E D a (look down j)
    change bit table (actualPhysicalEdge P T B C E D q (lowerRow dl dnBits j) m (rankIndex P i) (rankIndex P b)) = _ at e
    refine (canonical_edge raw table trees zz allocated aa ia ai (look down j) k).trans ?_
    rw [kq]
    have e' : bit table (edgeWord (rankIndex P i) (lo view)
      (IU4101PhysicalRecordRestriction.restriction P T B C E D (withTests (vary q m) (hi view)))) =
        IU823FO.bool (look dnBits j) := by
      simpa [actualPhysicalEdge,lowerRow,side,observed,expected,dl,view,lower_views_read P Pool L W B C E D a down hj] using e
    exact ⟨fun v => e'.symm.trans v,fun v => e'.trans v⟩
  · intro j hj
    have hul : j < lo ul := by simpa only [ul,upperPackets,lo_tab] using hj
    have h : plus (lo dl) j < lo (requests dl ul dnBits upBits) :=
      (request_len dl ul dnBits upBits).symm ▸ strictR _ hul
    have e := bits (plus (lo dl) j) h
    rw [reads_right dl ul dnBits upBits hul] at e
    refine (canonical_edge raw table trees zz allocated ia ba ib k (look up j)).trans ?_
    have nz : ¬ IU4102.void i := fun h => h _ (IU4103.succMem ai)
    have nl : ¬ IU4102.lim i := fun h => h.2 ⟨a,ai⟩
    change bit table (edgeWord (rankIndex P b) (lo (lowerView P Pool L W B C E D i k))
      (IU4101PhysicalRecordRestriction.restriction P T B C E D
        (withTests (allPacket P L W B C E D b (look up j)) (hi (lowerView P Pool L W B C E D i k))))) = 1 ↔ _
    rw [lowerView,ite_eq_right nz,ite_eq_right nl,kq,lo_cp,hi_cp]
    have no : (1 : N M) ≠ 0 := sn 0
    have e' : bit table (edgeWord (rankIndex P b) (physicalLabel (vary q m))
      (IU4101PhysicalRecordRestriction.restriction P T B C E D
        (withTests (allPacket P L W B C E D b (look up j)) (physicalWord P (vary q m))))) =
        IU823FO.bool (look upBits j) := by
      simpa [actualPhysicalEdge,upperRow,side,observed,expected,no,ul,
        upper_packets_read P L W B C E D b up hj] using e
    exact ⟨fun v => e'.symm.trans v,fun v => e'.trans v⟩

end IU4101ActualMixedChild
