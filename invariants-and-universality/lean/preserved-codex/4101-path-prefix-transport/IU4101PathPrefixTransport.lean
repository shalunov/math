import IU4101LateSlotsFresh

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101PhysicalFreeze IU4101FrozenAncestors
open IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101ClosedPathFreeze
open IU4101ContinuationSeparation IU4102.Native Classical
noncomputable section
namespace IU4101PathPrefixTransport
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 18000

/-- Transport one original physical slot through replacement of
the raw path by an arbitrary other path with the same initial
digits. No equivalence-chart assumption is used. -/
theorem slot_iff_prefix_digits {P : RawPlan M} {L W p q : M.obj}
    (trees : AddressTrees M.omega P.a L W) {r : N M}
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega) (d : N M) :
    slot P L W r p d = slot P L W r q d ↔
      ∀ j : N M, j ≤ d → read M p j.v = read M q j.v := by
  refine ⟨fun e j h => prefix_slot_reflects trees ar lr gp gq h e,?_⟩
  intro bits
  let a := slot P L W r p d
  let b := slot P L W r q d
  have same : lo a = lo b := by simp only [a,b,slot,lo_cp]
  have all : initial p (S d) = initial q (S d) := by
    obtain ⟨ga,_,pr⟩ := omega_initial P.H gp (S d)
    obtain ⟨gb,_,qr⟩ := omega_initial P.H gq (S d)
    apply IU4101TargetRows.old_graph_eq_read P.H ga gb
    intro j hj
    let k : N M := ⟨j,IU311Internal.bounded_nat (S d) j hj⟩
    exact (pr k hj).trans ((bits k (ltS.mp hj)).trans (qr k hj).symm)
  obtain ⟨_,_,na,_,_,_⟩ := slot_locates trees ar lr gp d
  obtain ⟨_,_,nb,_,_,_⟩ := slot_locates trees ar lr gq d
  change IU4102.rel L (rank P.I r) d.v (rank P.I (lo a)) at na
  change IU4102.rel L (rank P.I r) d.v (rank P.I (lo b)) at nb
  obtain ⟨bank,rb,gb,_,_⟩ := trees.words.slots _ _ _ _ (active_mem ar) na (original_succ d)
  have left := (slot_word_read trees (active_mem ar) na (hi a)).2
  have right := (slot_word_read trees (active_mem ar) nb (hi b)).2
  rw [slot_word_initial trees ar lr gp d] at left
  rw [slot_word_initial trees ar lr gq d] at right
  change IU4102.val (wordBank W (rank P.I (lo a))) (initial p (S d)) (hi a).v at left
  change IU4102.val (wordBank W (rank P.I (lo b))) (initial q (S d)) (hi b).v at right
  rw [← same,← all] at right
  rw [word_bank_read trees.words rb] at left right
  exact same_phys_slot (active_slot trees ar lr p d) (active_slot trees ar lr q d)
    (congrArg (rank P.I) same) (IU4103.unique gb left right)

/-- Actual tree-action path transport cannot collapse distinct
source paths on a fixed original ladder. -/
theorem moved_path_injective {P : RawPlan M} {L W U p q y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U) {r : N M}
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega)
    (py : MovedPath M.omega L W U (rank P.I r) p y)
    (qy : MovedPath M.omega L W U (rank P.I r) q y) :
    p = q := by
  apply IU4101TargetRows.old_graph_eq_read P.H gp gq
  intro j jw
  let d : N M := ⟨j,jw⟩
  have u := slot_moves trees act ar lr gp py d
  have v := slot_moves trees act ar lr gq qy d
  have rnk : lo (slot P L W r p d) = lo (slot P L W r q d) := by simp only [slot,lo_cp]
  rw [← rnk] at v
  have eq := same_phys_slot (active_slot trees ar lr p d) (active_slot trees ar lr q d)
    (congrArg (rank P.I) rnk) (act.distinct u v)
  exact (slot_iff_prefix_digits trees ar lr gp gq d).mp eq d (refl d)

end IU4101PathPrefixTransport
