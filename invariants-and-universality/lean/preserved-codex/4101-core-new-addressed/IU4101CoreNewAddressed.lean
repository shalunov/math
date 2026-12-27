import IU4101AddressedFreshMatch
import IU4101MixedWarmChild

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101PhysicalPacketRoster
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101LimitLocation IU4101PhysicalChildFiber
open IU4101ActualSuccessorNOR IU4101ActualMixedChild IU4101MixedWarmChild IU4101AddressedFreshMatch IU4101FreshScalar
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension
open IU4101LowerFamilyPlacement IU4101SuccessorRecords IU4101UpperSemanticPlacement IU4101LimitRungClasses
open IU4102.Native Classical
noncomputable section
open IU4101CanonicalRawPoint
namespace IU4101CoreNewAddressed
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 180000000
set_option maxRecDepth 32000

/-- Actual next addressed successor of the original raw diagram:
find the source parent under the earlier closed matching, choose a
new child meeting its simultaneous lower and upper raw tests, and
append to the literal target with a valid completion. The lower
and upper input rosters consist of the real earlier numeric slots. -/
theorem actual_new_addressed_match
    {P : RawPlan M} {Pool KP L C E Q W T A₀ G K M' B F' SS Y p D z u a i b value U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (ha : IU4102.ord P.a) (dx : M.mem D P.X)
    (raw : IU311Internal.Raw M Pool KP) {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (ua : M.mem u P.a) (aa : M.mem a P.a) (ia : M.mem i P.a) (ba : M.mem b P.a)
    (ai : IU4102.succ a i) (ib : IU4102.succ i b)
    {n w l : N M} (ir : IU4102.rel L u n.v i)
    (planeReal : IU4102.val T b (plane P T (rankIndex P b)))
    (act : TreeAction M.omega P.a L W U) (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (freshTarget : ¬ TargetUsed w (cp (rankIndex P i) l))
    (covered : Covered P L W w (rankIndex P i) l)
    (down up dnBits upBits part : N M) :
    let dl := lowerViews P Pool L W B C E D a down
    let ul := upperPackets P L W B C E D b up
    (∀ j k : N M, j < lo dl → k < lo dl → j ≠ k → lab dl j = lab dl k →
      ∃ o : N M, o < lo (word dl j) ∧ o < lo (word dl k) ∧
        symbolAt P B C E D (rankIndex P a) (look (word dl j) o) ≠
          symbolAt P B C E D (rankIndex P a) (look (word dl k) o)) →
    (∀ j k : N M, j < lo ul → k < lo ul → j ≠ k →
      ¬ SemanticRecord P B C E D (look ul j) (look ul k)) →
    ∃ slot : N M,
      (∀ j : N M, j < lo down →
        (RawTest (output P Pool L W T B C E D table) i slot.v (look down j).v value ↔
          IU823FO.bool (look dnBits j) = 1)) ∧
      (∀ j : N M, j < lo up →
        (RawTest (output P Pool L W T B C E D table) b (look up j).v slot.v value ↔
          IU823FO.bool (look upBits j) = 1)) ∧
      let v := appendPair w (cp (rankIndex P i) slot) (cp (rankIndex P i) l)
      Pre w v ∧ ClosedShape P L W v ∧ ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  intro dl ul low high
  obtain ⟨eq,ar⟩ := rank_index_actual ia
  have ir' : IU4102.rel L u n.v (rank P.I (rankIndex P i)) := eq.symm ▸ ir
  obtain ⟨word,gp,extend⟩ := addressed_fresh_match trees ua ar ir' act old com freshTarget covered
  let cap := scalarBound P L W B C E D i w
  obtain ⟨m,d,k,_,fresh,ks,_,attr,lower,upper⟩ :=
    actual_mixed_placement diagram tw ha dx raw lookup trees zz allocated ua aa ia ba ai ib ir gp
      (value:=value) planeReal down up dnBits upBits part cap low high
  have freshSlot : ¬ SourceUsed w (cp (rankIndex P i) k) := by
    rintro ⟨a,hit⟩
    exact fresh_above_bound (attr.symm ▸ fresh) hit
  have id : slotNumber W (rank P.I (rankIndex P i)) word n d = k := by rw [eq,← ks]
  have closed := extend d (id.symm ▸ freshSlot)
  simp only [id] at closed
  exact ⟨k,lower,upper,closed⟩

end IU4101CoreNewAddressed
