import IU4101ExtractOldPaths
import IU4101ContinuationSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101LookupBank IU4101InternalEnumeration IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff IU4101PathCutoff
open IU4101PhysicalFreeze IU4101FreezeRoster IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedPathFreeze
open IU4101ExtractOldPaths IU4102.Native Classical
noncomputable section
namespace IU4101WholeRosterCutoff
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def touchedRanks (w : N M) := tab (lo w) (fun i => lo (lo (look w i)))

theorem touched_read (w : N M) {j : N M} (hj : j < lo w) :
    look (touchedRanks w) j = lo (lo (look w j)) :=
  look_tab (a:=fun i => lo (lo (look w i))) (graph_exists
    (((Num.const w).look (Num.norm (V.root M))).lo.lo)) hj

theorem touched_active {P : RawPlan M} {L W : M.obj} {w : N M}
    (old : ClosedShape P L W w) (j : N M) (hj : j < lo (touchedRanks w)) :
    active P (look (touchedRanks w) j) := by
  have h : j < lo w := (show lo (touchedRanks w) = lo w from lo_tab _ _) ▸ hj
  rw [touched_read w h]
  exact old.2.2 _ _ ⟨j,h,(IU4101DenseMixed.pair_split _).symm⟩

/-- One genuine cutoff for the entire internally finite old path
roster. Both source and temporary target path families are
separated wherever distinct; each later rung on every old ladder
is beyond every old rank's incident neighborhood. -/
theorem actual_common_cutoff {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p U R Src Vt : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (trees : AddressTrees M.omega P.a L W) {w n : N M}
    (old : ClosedShape P L W w) (rows : Rows P L W U R Src Vt n) (start : N M) :
    ∃ cutoff : N M, start < cutoff ∧
      (∀ a j d : N M, a < lo (touchedRanks w) → j < n → cutoff ≤ d →
        Safe (rank P.I (look (touchedRanks w) a)) (rank P.I (rungIndex P L (ranked R j) d))) ∧
      (∀ j k d : N M, j < n → k < n → cutoff ≤ d → ranked R j = ranked R k →
        read M Src j.v ≠ read M Src k.v →
          slot P L W (ranked R j) (read M Src j.v) d ≠ slot P L W (ranked R k) (read M Src k.v) d) ∧
      ∀ j k d : N M, j < n → k < n → cutoff ≤ d → ranked R j = ranked R k →
        read M Vt j.v ≠ read M Vt k.v →
          slot P L W (ranked R j) (read M Vt j.v) d ≠ slot P L W (ranked R k) (read M Vt k.v) d := by
  let f := fun j => safeCutoff P L (ranked R j) (touchedRanks w) start
  have inside : Inside f := by
    let j := Num.norm (V.root M)
    let r := Num.norm ((V.const R).rd j.v)
    let i := Num.norm (V.last (base M))
    let dc := deadline_code P L r.up ((Num.const (touchedRanks w)).look i)
    let a := (Num.const (lo (touchedRanks w))).tab
      (show FnV (base M) (fun x k => deadline P L (ranked R (asN M x)) (look (touchedRanks w) k)) from dc)
    have code : Num (base M) (fun t => f (asN M t)) := by
      simpa only [f,safeCutoff,tab,hi_cp,ranked] using ((Num.const start).add a.hi)
    exact graph_exists code
  let m := S (plus start (stack f n))
  let c := pathCutoff Src n m
  let k := pathCutoff Vt n c
  have src : ∀ i : N M, i < n → IU4103.maps (read M Src i.v) M.omega M.omega := rows.source
  have tgt : ∀ i : N M, i < n → IU4103.maps (read M Vt i.v) M.omega M.omega := fun i h => (rows.moved i h).1
  have mc : m < c := (reached_after_depth (old:=m) (fun i h => natural_graph_on (src i h))).1
  have ck : c < k := (reached_after_depth (old:=c) (fun i h => natural_graph_on (tgt i h))).1
  have sm : start < m := ltS.mpr (leP _ _)
  refine ⟨k,IU823FO.trans sm (IU823FO.trans mc ck),?_,?_,?_⟩
  · intro a j d ha hj kd
    have fbound : f j ≤ m := le_of_lt (ltS.mpr (ll (stack_traces_bound inside hj) (leQ _ _)))
    have to : f j ≤ d := ll fbound (ll (le_of_lt (IU823FO.trans mc ck)) kd)
    exact (safe_cutoff_exists trees.height trees.ladders diagram (rows.activeRanks j hj) (rows.limitRanks j hj)
      (touchedRanks w) start (touched_active old)).2 a d ha to
  · intro j j' d hj hj' ld e dif
    rw [← e]
    exact frozen_same_tree_injective trees (rows.activeRanks j hj) (rows.limitRanks j hj)
      src hj hj' dif (ll (le_of_lt ck) ld)
  · intro j j' d hj hj' ld e dif
    rw [← e]
    exact frozen_same_tree_injective trees (rows.activeRanks j hj) (rows.limitRanks j hj)
      tgt hj hj' dif ld

end IU4101WholeRosterCutoff
