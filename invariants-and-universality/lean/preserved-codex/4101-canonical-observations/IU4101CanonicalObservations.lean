import IU4101CanonicalRawPoint

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101PhysicalPacketRoster IU4101CanonicalRawPoint
open IU4101LimitActualPath IU4101RankLabelledDemands IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin
open IU4101FirstSuccessorRestriction IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalObservations
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 15000

theorem words_entry {P : RawPlan M} {Pool L W B C E D i : M.obj} (ia : M.mem i P.a) (j : N M) :
    IU4101PhysicalEdgeRows.entry (words P Pool L W B C E D) i j =
      lowerView P Pool L W B C E D i j := by
  obtain ⟨g,e⟩ := built_graph P.a (P:=fun _ => True)
    (words_row_code P L W B C E (V.const Pool) (V.const D) (V.root M)) (fun _ _ => trivial)
  obtain ⟨h,f⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (lower_view_code P L W B C E (V.const Pool) (V.const D) (V.const i) (Num.norm (V.root M))).v
    (fun a _ => (lowerView P Pool L W B C E D i (asN M a)).ok)
  have g' : read M (words P Pool L W B C E D) i = wordsRow P Pool L W B C E D i :=
    read_old g ((e _ _).mpr ⟨ia,rfl⟩)
  have h' : read M (wordsRow P Pool L W B C E D i) j.v = (lowerView P Pool L W B C E D i j).v :=
    read_old h ((f _ _).mpr ⟨j.ok,by rw [asN_v]⟩)
  unfold IU4101PhysicalEdgeRows.entry
  rw [g',h',asN_v]

theorem canonical_edge {P : RawPlan M} {Pool K L W T B C E D z i j b : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (ij : IU4102.succ i j) (k l : N M) :
    let lview := lowerView P Pool L W B C E D i k
    let up := allPacket P L W B C E D j l
    RawTest (output P Pool L W T B C E D table) j l.v k.v b ↔
      bit table (edgeWord (rankIndex P j) (lo lview) (restriction P T B C E D (withTests up (hi lview)))) = 1 := by
  have ep := actual_endpoints (D:=D) (B:=B) (C:=C) (E:=E) raw trees zz allocated
  obtain ⟨xp,_,_,ed⟩ := actual_generated_raw (P:=P) T B C E D _ _ _ _ table ep
  let f := (P.raw _).mp xp
  obtain ⟨v,dv⟩ := IU4103.total f.family ja
  obtain ⟨w,hw⟩ := IU4103.total (f.roster dv) l.ok
  have readF := read_old f.family dv
  have readW := read_old (f.roster dv) hw
  have did : rank P.I (beforeRank P (rankIndex P j)) = i := by
    have p := (rank_index_actual ja).1
    exact (before_rank_actual (rank_index_actual ja).2 trees.height (p.symm ▸ ij)).1
  have ue : IU4101PhysicalEdgeRows.entry (packets P L W B C E D) j l =
      allPacket P L W B C E D j l := by
    unfold IU4101PhysicalEdgeRows.entry
    rw [((packet_roster_actual (D:=D) (B:=B) (C:=C) (E:=E) trees).2 j ja l).1,asN_v]
  have zbit := ed j ja ⟨i,ij⟩ k l
  rw [readF,readW] at zbit
  apply (rawTestBit f dv hw ij).trans
  refine zbit.trans ?_
  unfold edgeAt
  rw [did,(rank_index_actual ja).1,words_entry ia k,ue]

end IU4101CanonicalObservations
