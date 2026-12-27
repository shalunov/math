import IU4101LateRosterDock

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff IU4101PhysicalFreeze
open IU4101FreezeRoster IU4101FrozenAncestors IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101LateSlotsFresh IU4101PathPrefixTransport IU4101WholeRosterCutoff
open IU4101OrderedNumericWords IU4101ContinuationRoster IU4101LateRosterDock IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101ContinuationDenseLean
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 25000

theorem raw_limit_maps {P : RawPlan M} {x : M.obj}
    (hx : M.mem x P.X) {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (k : N M) : IU4103.maps (rawPath (rank P.I r) x k) M.omega M.omega := by
  let raw := (P.raw _).mp hx
  obtain ⟨f,h⟩ := IU4103.total raw.family (active_mem ar)
  have g := raw.limit _ _ h lr
  obtain ⟨p,a⟩ := IU4103.total g k.ok
  rw [rawPath,read_old raw.family h,read_old g a]
  exact (IU4103.typed g a).2

/-- If two original physical paths have determined different slots
at an earlier rank-depth, all their later occurrences are disjoint.
One may replace either path by another with the same initial digits
through the separating depth. -/
theorem late_unequal {P : RawPlan M} {L W p q : M.obj}
    (trees : AddressTrees M.omega P.a L W) {r d e k : N M}
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega)
    (dip : k ≤ d) (ne : slot P L W r p k ≠ slot P L W r q k) :
    slot P L W r p d ≠ slot P L W r q e := by
  intro hit
  have de := overlapping_path_slot_depth trees ar ar lr lr gp gq hit
  rw [← de] at hit
  apply ne
  apply (slot_iff_prefix_digits trees ar lr gp gq k).mpr
  intro j jd
  exact (slot_iff_prefix_digits trees ar lr gp gq d).mp hit j (ll jd dip)


theorem structural_prefix_trans {w v u : N M} (a : Pre w v) (b : Pre v u) : Pre w u :=
  ⟨ll a.1 b.1,fun j hj => (a.2 j hj).trans (b.2 j (tll hj a.1))⟩

/-- The completed finite suffix roster literally appends to the
already chosen match. This is stronger than setwise containment of
its pair relation and makes the same code usable for least fusion. -/
theorem run_extends_word (P : RawPlan M) (L W R X Y Z : M.obj)
    (w c n : N M) : Pre w (run P L W R X Y Z w c n) := by
  let F := fun j : N M => Pre w (run P L W R X Y Z w c j)
  let k := Num.norm (V.root M)
  have df : IU823FO.D (base M) (fun t => F (asN M t)) :=
    by
      let v := run_code P L W R X Y Z (Num.const w) (Num.const c) k
      let old := Num.const (A:=base M) w
      apply IU823FO.D.and (old.lo.le v.lo)
      apply IU823FO.D.allN
      let j := Num.norm (V.last (base M))
      exact (j.lt old.lo.up).imp ((old.up.look j).eq (v.up.look j))
  have z : F 0 := by
    unfold F
    rw [run_zero]
    exact ⟨refl _,fun _ _ => rfl⟩
  have s (j : N M) (f : F j) : F (S j) := by
    unfold F at *
    rw [run_succ]
    refine structural_prefix_trans f ?_
    unfold IU4101ContinuationBlock.extend
    obtain ⟨le,e⟩ := IU4101OrderedNumericWords.append_left
      (run P L W R X Y Z w c j)
      (tab (pathLen Z j)
        (IU4101ContinuationBlock.pair P L W (read M X j.v) (read M Y j.v) (ranked R j) c))
    exact ⟨le,fun i hi => (e i hi).symm⟩
  exact df.ind z s n

end IU4101ContinuationDenseLean
