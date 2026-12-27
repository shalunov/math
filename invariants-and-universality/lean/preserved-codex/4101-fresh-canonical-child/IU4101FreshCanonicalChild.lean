import IU4101AddressedPacket

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101PhysicalPacketRoster IU4101AddressedPacket IU4101PhysicalEdgeRows IU4101OrdinalAlphabet
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalCandidate IU4101PhysicalChildFiber
open IU4101PhysicalInteger IU4101LimitLocation IU4101LimitActualPath IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101PhysicalLookupJoin IU4101RankLabelledDemands IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRestriction IU4102.Native Classical
noncomputable section
namespace IU4101FreshCanonicalChild
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 15000

def replaceScalar (q m : N M) := cp m (hi q)

theorem replace_scalar_first {P : RawPlan M} {B C E D : M.obj} {s r q : N M}
    (origin : First P B C E D s r q) (m : N M) :
    First P B C E D s r (replaceScalar q m) := by
  refine ⟨by simpa only [Valid,replaceScalar,hi_cp] using origin.1,?_⟩
  intro t h vt e
  have eq : lo t = m := by
    have a := (op_inj e).1
    exact (N.ext a).trans (lo_cp _ _)
  have tw : t = cp m (hi t) := (IU4101DenseMixed.pair_split t).symm.trans
    (congrArg (fun z => cp z (hi t)) eq)
  have small : hi t < hi q := by
    rcases IU823FO.total (hi t) (hi q) with (z|lt)|gt
    · have e' : t = replaceScalar q m := tw.trans (congrArg (cp m) z)
      exact ((IU823FO.ir _ (e' ▸ h))).elim
    · exact lt
    · exact (IU823FO.ir _ (IU823FO.trans (show cp m (hi q) < t by
        rw [tw]; exact cp_lt (strictR _ gt)) h)).elim
  have oldSmall : replaceScalar t (lo q) < q := by
    have z := cp_lt (strictR (lo q) small)
    calc
      replaceScalar t (lo q) = cp (lo q) (hi t) := rfl
      _ < cp (lo q) (hi q) := z
      _ = q := IU4101DenseMixed.pair_split q
  apply origin.2 (replaceScalar t (lo q)) oldSmall (by simpa only [Valid,replaceScalar,hi_cp] using vt)
  have body := (op_inj e).2
  simpa only [recordAt,replaceScalar,lo_cp,hi_cp] using congrArg (M.ordered (lo q).v) body

theorem canonical_template_has_slot {P : RawPlan M} {B C E D : M.obj} {s r x : N M}
    (f : First P B C E D s r x) :
    ∃ j : N M, localRecordCode P B C E D s r j = x := by
  have mem := (first_indices_read P B C E D s r x).mpr f
  exact IU4101InternalEnumeration.enum_onto (first_indices_unbounded P B C E D s r) mem

/-- One actual prescribed child fiber. A first-occurrence body
remains first under every fresh scalar, and each such packet is
literally realized at an original physical child. No semantic
alias or assumed candidate record occurs after the lookup. -/
theorem actual_vary_child {P : RawPlan M} {L W B C E D u i p : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a)
    {n : N M} (ir : IU4102.rel L u n.v i) (gp : IU4103.maps p n.v M.omega)
    {x : N M} (first : First P B C E D (beforeRank P (rankIndex P i)) (rankIndex P i) x)
    (m : N M) :
    let par := if n = 0 then noParent M else parentFrom P (along P L B C E D p (rankIndex P u) n)
    let q := packet (beforeRank P (rankIndex P i)) (rankIndex P i) par x
    ∃ j k : N M, k = slotNumber W i p n j ∧
      IU4102.val (wordBank W i) (childWord p n j) k.v ∧
      allPacket P L W B C E D i k = vary q m := by
  obtain ⟨j,hj⟩ := canonical_template_has_slot (replace_scalar_first first m)
  obtain ⟨ch,e⟩ := child_packet_exact (B:=B) (C:=C) (E:=E) (D:=D) trees ua ir gp j
  refine ⟨j,_,rfl,ch,?_⟩
  rw [e]
  unfold packetAt
  rw [hj]
  simp only [replaceScalar,IU4101PhysicalPacketRoster.packet,vary,lo_cp,hi_cp,sRank,rRank,tests,
    IU4101RenderedRestrictionWords.datum,parentPart,recordPart]

end IU4101FreshCanonicalChild
