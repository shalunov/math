import IU4101PhysicalLookupJoin

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101LookupBank IU4101RankLabelledDemands IU4101RenderedRestrictionWords IU4101SuccessorRecords
open IU4101PhysicalRecordRestriction IU4101PhysicalInteger IU4101PhysicalLabelWord IU4101PhysicalLookupJoin Classical
noncomputable section
namespace IU4101PhysicalCandidate
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

def realize (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  recordAt P B C E D (sRank q) (rRank q) (recordPart q)

theorem realize_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (dD : V A D)
    {q : Γ → N M} (dq : Num A q) : V A (fun x => realize P B C E (D x) (q x)) :=
  record_at_code P B C E dD dq.lo dq.hi.lo dq.hi.hi.hi.hi

theorem realized_legal {P : RawPlan M} {B C E D : M.obj} {q : N M}
    (d : Distinct P B C E D (sRank q) (triples q)) :
    LogicalRecord P B C E D (sRank q) (rRank q) (realize P B C E D q) :=
  encoded_record.mpr ⟨recordPart q,d,rfl⟩

theorem scalar_exact (P : RawPlan M) (B C E D : M.obj) (q : N M) :
    keyOf M (realize P B C E D q) = (integer q).v := by
  unfold realize recordAt integer
  exact key_of_ordered _ _

theorem distinct_realized (P : RawPlan M) (B C E D : M.obj) (q : N M) {u v : N M} (e : u ≠ v) :
    realize P B C E D (vary q u) ≠ realize P B C E D (vary q v) := by
  intro eq
  apply e
  apply N.ext
  simpa only [scalar_exact,integer_vary] using congrArg (keyOf M) eq

/-- Actual ordinary ungrouped successor record, on the original typed
alphabet/ordered-triple carrier, with every prescribed literal bit.
The parent field is unchanged; a proof of the separated tuple
condition is still required when deriving the unrestricted printed
placement property. -/
theorem actual_successor_candidate {P : RawPlan M} {T : Real M}
    (ht : IU4101DualSuccessorPlacement.UniformLookup T) (Tobj B C E D : M.obj)
    (q w part b r s : N M) (rs : r ≠ s)
    (keys : Distinct P B C E D (sRank q) (triples q))
    (sep : Separated (physicalDemands P Tobj B C E D q w)) :
    ∃ n : N M, lo n = part ∧ b < n ∧
      LogicalRecord P B C E D (sRank q) (rRank q) (realize P B C E D (vary q n)) ∧
      keyOf M (realize P B C E D (vary q n)) = n.v ∧
      parentPart (vary q n) = parentPart q ∧
      (∀ i : N M, i < lo w → bit T (actualPhysicalEdge P Tobj B C E D q (look w i) n r s) =
        expected (look w i)) := by
  obtain ⟨n,hp,hb,h⟩ := fixed_physical_lookup ht Tobj B C E D q w part b r s rs sep
  have g : Distinct P B C E D (sRank (vary q n)) (triples (vary q n)) := by
    simpa only [sRank_vary,triples_vary] using keys
  have y := realized_legal g
  rw [sRank_vary,rRank_vary] at y
  exact ⟨n,hp,hb,y,(scalar_exact P B C E D _).trans (congrArg N.v (integer_vary q n)),parent_vary q n,h⟩

end IU4101PhysicalCandidate
