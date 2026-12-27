import IU4101LimitFreshSlot
import IU4101LimitEndpointPlacement
import IU4101PhysicalPacketRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101LimitActualPath IU4101CanonicalLimitRoster
open IU4101CanonicalLimitPacket IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension
open IU4101FreeSlotAction IU4101FreeFreshMatch IU4101TemporaryTreeCompletion IU4101LookupBank
open IU4101ActualSuccessorNOR IU4101PhysicalCandidate IU4101LimitMarkerDigits IU4101SuccessorRecords IU4101LimitFreshSlot IU4101LimitEndpointPlacement IU4101PhysicalPacketRoster
open IU4101RankLabelledDemands IU4101UpperFieldRoster IU4101UpperSemanticPlacement
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101PhysicalLookupJoin
open IU4102.Native Classical
noncomputable section
namespace IU4101CoreNewLimit
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 165000000
set_option maxRecDepth 28500

/-- Choose an actual unused canonical limit branch with the exact
already matched source rung prefix. At the true successor above
that limit, all simultaneously prescribed upper tests use the
same original table. Append the new limit slot at its requested
target in the existing physical matching. -/
theorem actual_new_limit_match {P : RawPlan M}
    {L C E Q W T A₀ G K M' B F' SS Y p D z U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (trees : AddressTrees M.omega P.a L W) (tw : IU4102.tower M.omega P.a L C E Q)
    (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a) (dx : M.mem D P.X)
    (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r t : N M} (ra : active P r) (ta : active P t)
    (lr : IU4102.lim (rank P.I r)) (rt : IU4102.succ (rank P.I r) (rank P.I t))
    (pZ : IU4102.val T (rank P.I t) (plane P T t))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    {w l : N M} (act : TreeAction M.omega P.a L W U) (old : ClosedShape P L W w)
    (com : Completes P.a P.I U w) (freshTarget : ¬ TargetUsed w (cp r l))
    (pref upper bits part : N M)
    (us : ∀ i : N M, i < lo upper → sRank (look upper i) = r)
    (ut : ∀ i : N M, i < lo upper → rRank (look upper i) = t)
    (ud : ∀ i j : N M, i < lo upper → j < lo upper → i ≠ j →
      ¬ SemanticRecord P B C E D (look upper i) (look upper j)) :
    let packets := oldPackets P L B C E D r pref
    let free := completeTestWord P T B C E D r t upper
    let word := endpointWord P L r packets free
    ∃ k m : N M,
      (∀ j : N M, j < lo pref →
        read M (rankedBranch P L W B C E D r k) j.v = (look pref j).v) ∧
      (∀ i : N M, i < lo upper →
        bit table (edgeWord t (cp m (endpointLabelBody packets free))
          (restriction P T B C E D (withTests (look upper i) word))) = IU823FO.bool (look bits i)) ∧
      let v := appendPair w (cp r k) (cp r l)
      Pre w v ∧ ClosedShape P L W v ∧
        ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  let packets := oldPackets P L B C E D r pref
  let free := completeTestWord P T B C E D r t upper
  let cap := limitCap P L W B C E D r w
  have len : lo packets = lo pref := lo_tab _ _
  have keys (j : N M) (jl : j < lo packets) : Distinct P B C E D (sRank (look packets j)) (triples (look packets j)) := by
    change Distinct P B C E D (sRank (look (oldPackets P L B C E D r pref) j)) (triples (look (oldPackets P L B C E D r pref) j))
    rw [old_packet_read P L B C E D r pref (len ▸ jl)]
    have g := along_exact P L B C E D (pad pref) r j
    rw [g.1]
    exact g.2.2.2.1
  have ranks (j : N M) (jl : j < lo packets) : rRank (look packets j) = rungIndex P L r j := by
    change rRank (look (oldPackets P L B C E D r pref) j) = _
    rw [old_packet_read P L B C E D r pref (len ▸ jl)]
    exact (along_exact P L B C E D (pad pref) r j).2.1
  obtain ⟨m,_,large,_,_,_,_,bits'⟩ :=
    actual_limit_occurrence diagram tw lad ha dx ra ta lr rt pZ lookup packets upper bits part cap keys ranks us ut ud
  obtain ⟨k,q,more⟩ := fresh_limit_append trees zz allocated ra lr (pref:=pref) (free:=free) large act old com freshTarget
  refine ⟨k,m,?_,bits',more⟩
  intro j jj
  rw [q]
  exact (actual_canonical_branch trees zz allocated ra lr pref m free).2.1 j jj

end IU4101CoreNewLimit
