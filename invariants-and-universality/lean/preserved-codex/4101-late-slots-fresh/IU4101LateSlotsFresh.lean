import IU4101ClosedPathFreeze
import IU4101ContinuationSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101ClosedPathFreeze
open IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension IU4101TemporaryTreeCompletion
open IU4101OrderedNumericWords IU4101FrozenAncestors IU4102.Native Classical
noncomputable section
namespace IU4101LateSlotsFresh
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 19000

theorem overlapping_path_slot_depth {P : RawPlan M} {L W x y : M.obj}
    (trees : AddressTrees M.omega P.a L W) {r s : N M}
    (ar : active P r) (br : active P s) (lr : IU4102.lim (rank P.I r)) (ls : IU4102.lim (rank P.I s))
    (gx : IU4103.maps x M.omega M.omega) (gy : IU4103.maps y M.omega M.omega)
    {n d : N M} (same : slot P L W r x n = slot P L W s y d) :
    n = d := by
  obtain ⟨_,_,a,_,_,_⟩ := slot_locates trees ar lr gx n
  obtain ⟨_,_,b,_,_,_⟩ := slot_locates trees br ls gy d
  rw [← same] at b
  exact N.ext (trees.spaced.noOverlap _ _ _ _ _ (active_mem ar) (active_mem br) a b).2

/-- No new occurrence at or beyond the cutoff can be an old
matched slot, on either side, on any of the actual old ladders.
Old realized vertices are ruled out by rank safety; frozen prefixes
are ruled out by disjoint ladder/rung provenance. No assumption
that the desired target path was moved by the temporary action. -/
theorem fresh_after_closed_freeze {P : RawPlan M} {L W U R X Y p q : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    {w n r d c : N M} (old : ClosedShape P L W w)
    (rows : Rows P L W U R X Y n) (late : c ≤ d)
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega)
    (avoid : ∀ i j : N M, Meets w i j →
      rank P.I (lo i) ≠ rank P.I (lo (slot P L W r p d))) :
    let v := append w (freezeRoster P L W R X Y c n)
    ¬ SourceUsed v (slot P L W r p d) ∧ ¬ TargetUsed v (slot P L W r q d) := by
  let a := slot P L W r p d
  let b := slot P L W r q d
  have eq : lo a = lo b := by simp only [a,b,slot,lo_cp]
  constructor
  · rintro ⟨j,hit⟩
    rcases append_meets_iff.mp hit with one|two
    · exact avoid _ _ one rfl
    · obtain ⟨k,hk,d',hd,e⟩ := (roster_membership P L W R X Y c n _ _).mp two
      have kd : d' < c := (show lo (rowFreeze P L W R X Y c k) = c from lo_tab _ _) ▸ hd
      have pair := (freeze_read P L W (ranked R k) (read M X k.v) (read M Y k.v) kd).symm.trans e
      have source : slot P L W (ranked R k) (read M X k.v) d' = a := by
        simpa only [lo_cp] using congrArg lo pair
      have de := overlapping_path_slot_depth trees (rows.activeRanks k hk) ar (rows.limitRanks k hk) lr
        (rows.source k hk) gp source
      exact nlt late (de ▸ kd)
  · rintro ⟨i,hit⟩
    rcases append_meets_iff.mp hit with one|two
    · have ranks : lo i = lo b := old.1.2.1 _ _ one
      exact avoid _ _ one (congrArg (rank P.I) (ranks.trans eq.symm))
    · obtain ⟨k,hk,d',hd,e⟩ := (roster_membership P L W R X Y c n _ _).mp two
      have kd : d' < c := (show lo (rowFreeze P L W R X Y c k) = c from lo_tab _ _) ▸ hd
      have pair := (freeze_read P L W (ranked R k) (read M X k.v) (read M Y k.v) kd).symm.trans e
      have target : slot P L W (ranked R k) (read M Y k.v) d' = b := by
        simpa only [hi_cp] using congrArg hi pair
      have de := overlapping_path_slot_depth trees (rows.activeRanks k hk) ar (rows.limitRanks k hk) lr
        (rows.moved k hk).1 gq target
      exact nlt late (de ▸ kd)

end IU4101LateSlotsFresh
