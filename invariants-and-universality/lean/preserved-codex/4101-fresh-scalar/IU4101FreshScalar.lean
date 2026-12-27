import IU4101PhysicalRecordRestriction
import IU4101PhysicalPacketRoster
import IU4101TemporaryTreeCompletion
import IU4101ContinuationSeparation
import IU4101LookupBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalRecordRestriction IU4101PhysicalPacketRoster
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101FreezeRoster IU4101ConeSupport IU4101LookupBank IU4101FiniteTreeExtension IU4101RungSpacing IU4101ContinuationSeparation IU4102.Native Classical
noncomputable section
namespace IU4101FreshScalar
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 23000

def occupied (P : RawPlan M) (L W B C E D i : M.obj) (w j : N M) :=
  IU4101PhysicalRecordRestriction.integer (allPacket P L W B C E D i (hi (lo (look w j))))

def scalarBound (P : RawPlan M) (L W B C E D i : M.obj) (w : N M) :=
  stack (occupied P L W B C E D i w) (lo w)

theorem occupied_code (P : RawPlan M) (L W B C E : M.obj)
    {D i : Γ → M.obj} {w j : Γ → N M} (dD : V A D) (di : V A i)
    (dw : Num A w) (dj : Num A j) :
    Num A (fun t => occupied P L W B C E (D t) (i t) (w t) (j t)) :=
  let q := all_packet_code P L W B C E dD di (dw.look dj).lo.hi
  q.hi.hi.hi.hi.lo

/-- Placing a canonical successor record with scalar above this
internal bound guarantees an unused actual source slot in the
original closed matching. Numeric index itself need not be large. -/
theorem fresh_above_bound {P : RawPlan M} {L W B C E D i : M.obj} {w r s q : N M}
    (large : scalarBound P L W B C E D i w <
      IU4101PhysicalRecordRestriction.integer (allPacket P L W B C E D i s)) :
    ¬ Meets w (cp r s) q := by
  rintro ⟨j,jw,je⟩
  have sb := stack_traces_bound (n:=lo w)
    (graph_exists (occupied_code P L W B C E (V.const D) (V.const i)
      (Num.const w) (Num.norm (V.root M)))) jw
  change occupied P L W B C E D i w j ≤ scalarBound P L W B C E D i w at sb
  unfold occupied at sb
  rw [je,lo_cp,hi_cp] at sb
  exact nlt sb large

/-- Adding an actual rank-aligned pair exposed by a full original
completion yields a genuine closed next match as soon as the proper
target ancestors were visited earlier. Identity with the new node
itself is allowed; no independent parent incidence is postulated. -/
theorem closed_append_from_action {P : RawPlan M} {L W U : M.obj}
    (act : TreeAction M.omega P.a L W U) {w r k l : N M}
    (old : ClosedShape P L W w) (ar : active P r)
    (com : Completes P.a P.I U (appendPair w (cp r k) (cp r l)))
    (ancestors : ∀ i, M.mem i P.a → IU4102.val P.I i (cp r k |> lo).v →
      ∀ u : M.obj, M.mem u P.a → ∀ (n h b : N M), active P h →
      IU4102.rel L u n.v (rank P.I h) →
      DescendsThrough L W u (rank P.I h) n b i (hi (cp r l)) →
      cp h b = cp r l ∨ TargetUsed w (cp h b)) :
    ClosedShape P L W (appendPair w (cp r k) (cp r l)) := by
  let v := appendPair w (cp r k) (cp r l)
  have tags (i j : N M) (m : Meets v i j) : SameRank i j ∧ active P (lo i) := by
    rcases (meets_append _ _ _ _ _).mp m with q|⟨rfl,rfl⟩
    · exact ⟨old.1.2.1 _ _ q,old.2.2 _ _ q⟩
    · exact ⟨by simp only [SameRank,lo_cp],by simpa only [lo_cp] using ar⟩
  have rel : IU4101FreezeRoster.Respects P U v := fun i j h =>
    let q := tags i j h
    ⟨q.1,com i j h _ (active_mem q.2) q.2⟩
  obtain ⟨con,par⟩ := respects_coherence act rel
  refine ⟨⟨con,fun i j h => (tags i j h).1,par⟩,?_,fun i j h => (tags i j h).2⟩
  intro p q pq i ia ip u ua n h b hr lr desc
  rcases (meets_append _ _ _ _ _).mp pq with m|⟨rfl,rfl⟩
  · obtain ⟨z,hit⟩ := old.2.1 p q m i ia ip u ua n h b hr lr desc
    exact ⟨z,(meets_append _ _ _ _ _).mpr (.inl hit)⟩
  · rcases ancestors i ia ip u ua n h b hr lr desc with e|⟨z,hit⟩
    · exact ⟨cp r k,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,e⟩)⟩
    · exact ⟨z,(meets_append _ _ _ _ _).mpr (.inl hit)⟩

end IU4101FreshScalar
