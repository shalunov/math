import IU4101MixedTemplate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101OrdinalRecordRoster IU4101OrdinalAlphabet IU4101ActualRankQueries IU4101PhysicalPacketRoster IU4101PhysicalEdgeRows
open IU4101LimitActualPath IU4101LimitLocation IU4101PhysicalChildFiber IU4101CanonicalRawPoint IU4101ActualMixedChild
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101UpperSemanticPlacement
open IU4101LowerFamilyPlacement IU4101MixedTemplate IU4101ActualSuccessorNOR IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRestriction IU4102.Native Classical
noncomputable section
namespace IU4101MixedWarmChild
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 22000

theorem before_eq_index {P : RawPlan M} {i j : M.obj} (ha : IU4102.ord P.a)
    (ja : M.mem j P.a) (ij : IU4102.succ i j) :
    beforeRank P (rankIndex P j) = rankIndex P i := by
  obtain ⟨h,active⟩ := rank_index_actual ja
  obtain ⟨b,yes⟩ := before_rank_actual active ha (h.symm ▸ ij)
  exact (rank_index_read (b ▸ yes)).symm

/-- Real mixed successor move at any actually addressed original
rank that has a following rank. The physical canonical child under
the prescribed word has all finitely many consistent lower and
upper observations with arbitrarily large scalar in every part.
The two finite rosters are concrete original slots throughout. -/
theorem actual_mixed_placement
    {P : RawPlan M} {Pool KP L C E Q W T A₀ G K M' B F' SS Y p D z u a i b old value : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (ha : IU4102.ord P.a) (dx : M.mem D P.X)
    (raw : IU311Internal.Raw M Pool KP) {table : Real M} (lookup : UniformLookup table)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (ua : M.mem u P.a) (aa : M.mem a P.a) (ia : M.mem i P.a) (ba : M.mem b P.a)
    (ai : IU4102.succ a i) (ib : IU4102.succ i b)
    {n : N M} (ir : IU4102.rel L u n.v i) (gp : IU4103.maps old n.v M.omega)
    (planeReal : IU4102.val T b (plane P T (rankIndex P b)))
    (down up dnBits upBits part bound : N M) :
    let dl := lowerViews P Pool L W B C E D a down
    let ul := upperPackets P L W B C E D b up
    (∀ j k : N M, j < lo dl → k < lo dl → j ≠ k → lab dl j = lab dl k →
      ∃ o : N M, o < lo (word dl j) ∧ o < lo (word dl k) ∧
        symbolAt P B C E D (rankIndex P a) (look (word dl j) o) ≠
          symbolAt P B C E D (rankIndex P a) (look (word dl k) o)) →
    (∀ j k : N M, j < lo ul → k < lo ul → j ≠ k →
      ¬ SemanticRecord P B C E D (look ul j) (look ul k)) →
    ∃ scalar digit slot : N M, lo scalar = part ∧ bound < scalar ∧
      slot = slotNumber W i old n digit ∧ IU4102.val (wordBank W i) (childWord old n digit) slot.v ∧
      IU4101PhysicalRecordRestriction.integer (allPacket P L W B C E D i slot) = scalar ∧
      (∀ j : N M, j < lo down →
        (RawTest (output P Pool L W T B C E D table) i slot.v (look down j).v value ↔
          IU823FO.bool (look dnBits j) = 1)) ∧
      ∀ j : N M, j < lo up →
        (RawTest (output P Pool L W T B C E D table) b (look up j).v slot.v value ↔
          IU823FO.bool (look upBits j) = 1) := by
  let dl := lowerViews P Pool L W B C E D a down
  let ul := upperPackets P L W B C E D b up
  dsimp only
  intro low high
  let s := rankIndex P a
  let r := rankIndex P i
  let t := rankIndex P b
  let par := if n = 0 then noParent M else parentFrom P (along P L B C E D old (rankIndex P u) n)
  let q := IU4101PhysicalPacketRoster.packet s r par (blankCode 0)
  have sr : IU4102.succ (rank P.I s) (rank P.I r) := by
    change IU4102.succ (rank P.I (rankIndex P a)) (rank P.I (rankIndex P i))
    rwa [(rank_index_actual aa).1,(rank_index_actual ia).1]
  have rt : IU4102.succ (rank P.I r) (rank P.I t) := by
    change IU4102.succ (rank P.I (rankIndex P i)) (rank P.I (rankIndex P b))
    rwa [(rank_index_actual ia).1,(rank_index_actual ba).1]
  have prv : beforeRank P t = r := before_eq_index ha ba ib
  have lowPr : beforeRank P r = s := before_eq_index ha ia ai
  have tr (j : N M) (hj : j < lo ul) : sRank (look ul j) = r ∧ rRank (look ul j) = t := by
    have h' : j < lo up := (show lo ul = lo up from lo_tab _ _) ▸ hj
    rw [upper_packets_read P L W B C E D b up h']
    have info := (packet_roster_actual (B:=B) (C:=C) (E:=E) (D:=D) trees).2 b ba (look up j)
    exact ⟨info.2.1.trans prv,info.2.2.1⟩
  have pz : IU4102.val T (rank P.I t) (plane P T t) := by
    change IU4102.val T (rank P.I (rankIndex P b)) _
    rwa [(rank_index_actual ba).1]
  have qs : sRank q = s := lo_cp _ _
  have qr : rRank q = r := by simp only [q,IU4101PhysicalPacketRoster.packet,rRank,hi_cp,lo_cp]
  obtain ⟨x,hx,sep⟩ := mixed_template diagram tw trees.ladders ha dx
    (rank_index_actual aa).2 (rank_index_actual ia).2 (rank_index_actual ba).2 sr rt pz
    q dl ul dnBits upBits qs qr low (fun j hj => (tr j hj).1) (fun j hj => (tr j hj).2) high
  change First P B C E D s r x at hx
  have sep' : _ := sep
  have pp : parentPart q = par := by
    simp only [q,IU4101PhysicalPacketRoster.packet,parentPart,IU4101RenderedRestrictionWords.datum,hi_cp,lo_cp]
  change beforeRank P (rankIndex P i) = rankIndex P a at lowPr
  rw [pp,← lowPr] at sep'
  change First P B C E D (rankIndex P a) (rankIndex P i) x at hx
  rw [← lowPr] at hx
  obtain ⟨m,d,k,mp,mb,kd,kv,kq,lo,hi⟩ :=
    actual_mixed_child (T:=T) (value:=value) raw lookup trees zz allocated ua aa ia ba ai ib ir gp hx
      down up dnBits upBits part bound sep'
  refine ⟨m,d,k,mp,mb,kd,kv,?_,lo,hi⟩
  rw [kq,IU4101PhysicalInteger.integer_vary]

end IU4101MixedWarmChild
