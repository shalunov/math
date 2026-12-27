import IU4101MixedPhysicalPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload
open IU4101LookupBank IU4101RankLabelledDemands IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101PhysicalLookupJoin IU4101PhysicalInteger IU4101LowerFamilyPlacement IU4101PhysicalCandidate
open IU4101MixedPhysicalPlacement IU4101SuccessorRecords Classical
noncomputable section
namespace IU4101TerminalSuccessor
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

theorem terminal_request_read (l b : N M) {i : N M} (hI : i < lo l) :
    look (leftRequests l b) i = lowerRow l b i :=
  look_tab (a:=lowerRow l b) (graph_exists (let i := Num.norm (V.root M)
    (Num.const 0).cp (((Num.const l).look i).cp ((Num.const b).look i)))) hI

theorem terminal_lower_separation {P : RawPlan M} (T B C E D : M.obj) (q l b : N M)
    (left : ∀ i j : N M, i < lo l → j < lo l → i ≠ j →
      lowerView P T B C E D q l i ≠ lowerView P T B C E D q l j) :
    Separated (physicalDemands P T B C E D q (leftRequests l b)) := by
  let v := leftRequests l b
  let f := physicalDemands P T B C E D q v
  have lf : lo f = lo v := lo_tab _ _
  have lv : lo v = lo l := lo_tab _ _
  intro i j hf hg ne _ eq
  have ia : i < lo v := lf ▸ hf
  have ja : j < lo v := lf ▸ hg
  have ib : i < lo l := lv ▸ ia
  have jb : j < lo l := lv ▸ ja
  rw [physical_demands_read P T B C E D q v ia,physical_demands_read P T B C E D q v ja,
    terminal_request_read l b ib,terminal_request_read l b jb,
    (left_compiled T B C E D q l b i).2,(left_compiled T B C E D q l b j).2] at eq
  exact left i j ib jb ne eq

/-- Actual terminal ordinary successor placement. No upper rank,
upper plane or upper vertex is required: every lookup request has
the lower tag. In particular this handles a last retained successor. -/
theorem actual_terminal_vertex {P : RawPlan M} {table : Real M} {s r : N M}
    (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (sa : active P s) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (T B C E D : M.obj) (q l bits part bound : N M)
    (sq : sRank q = s) (rq : rRank q = r)
    (old : ∀ i j : N M, i < lo l → j < lo l → i ≠ j → lab l i = lab l j →
      ∃ k : N M, k < lo (IU4101LowerFamilyPlacement.word l i) ∧
        k < lo (IU4101LowerFamilyPlacement.word l j) ∧
        symbolAt P B C E D s (look (IU4101LowerFamilyPlacement.word l i) k) ≠
          symbolAt P B C E D s (look (IU4101LowerFamilyPlacement.word l j) k)) :
    let a := placed P B C E D q l
    ∃ n : N M, lo n = part ∧ bound < n ∧
      LogicalRecord P B C E D s r (realize P B C E D (vary a n)) ∧
      keyOf M (realize P B C E D (vary a n)) = n.v ∧ parentPart (vary a n) = parentPart q ∧
      IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)) ∧
      ∀ i : N M, i < lo l →
        bit table (actualPhysicalEdge P T B C E D a (lowerRow l bits i) n r (S r)) =
          IU823FO.bool (look bits i) := by
  let a := placed P B C E D q l
  have t := actual_lower_family_separation (T:=T) (B:=B) (C:=C) (E:=E) (D:=D) (sq.symm ▸ sa) l
    (by simpa only [sq] using old)
  have u := terminal_lower_separation T B C E D a l bits t.2
  obtain ⟨n,np,nb,h,hn,pa,bitsAt⟩ := actual_successor_candidate lookup T B C E D a (leftRequests l bits)
    part bound r (S r) (ne_of_lt (next _)) t.1 u
  have k := set_triples_read q (IU4101ChosenKeyRoster.triples P B C E D (sRank q) (names l (lo l)))
  have s0 : sRank a = s := k.1.trans sq
  have r0 : rRank a = r := k.2.1.trans rq
  have s' : IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)) := by rwa [s0,r0]
  rw [s0,r0] at h
  refine ⟨n,np,nb,h,hn,pa.trans k.2.2.2.1,s',fun i hI => ?_⟩
  have vi : i < lo (leftRequests l bits) := (lo_tab _ _).symm ▸ hI
  have y := bitsAt i vi
  rw [terminal_request_read l bits hI] at y
  simpa only [expected,lowerRow,hi_cp] using y

end IU4101TerminalSuccessor
