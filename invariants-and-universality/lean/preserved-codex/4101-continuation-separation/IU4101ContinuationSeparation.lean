import IU4101FreezeRoster
import IU4101RungSpacing

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalFreeze IU4101FrozenAncestors IU4101FreezeRoster IU4102.Native Classical
noncomputable section
namespace IU4101ContinuationSeparation
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 75000000
set_option maxRecDepth 16000

theorem natural_graph_on {p : M.obj} (gp : IU4103.maps p M.omega M.omega) :
    IU311Internal.On M M.omega p := by
  intro a
  constructor
  · intro ha
    obtain ⟨i,j,hi,_,bij⟩ := gp.1 a ha
    have v : IU4102.val p i j := ⟨a,ha,bij⟩
    exact ⟨i,hi,((pair_iff _ _ _).mp bij).trans (congrArg (M.ordered i) (read_old gp v).symm)⟩
  · rintro ⟨i,hi,rfl⟩
    exact (val_iff _ _ _).mp (legal_read_old gp hi)

/-- Same actual allocated rank, same physical slot implies agreement
on each digit at or below that physical prefix. This uses genuine
injectivity of the enumerated finite words, not the quotient values. -/
theorem prefix_slot_reflects {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega)
    {j n : N M} (h : j ≤ n) (e : slot P L W r p n = slot P L W r q n) :
    read M p j.v = read M q j.v := by
  have a := slot_locates trees ar lr gp n
  have b := slot_locates trees ar lr gq n
  let k := (hi (slot P L W r p n)).v
  let u := rank P.I (rungIndex P L r n)
  have la : PhysicalLocation M.omega L W (rank P.I r) p n.v u k := by
    simpa only [u,k,slot,lo_cp] using a
  have lb : PhysicalLocation M.omega L W (rank P.I r) q n.v u k := by
    have eq : (hi (slot P L W r q n)).v = k := congrArg (fun x => (hi x).v) e.symm
    have b' : PhysicalLocation M.omega L W (rank P.I r) q n.v u (hi (slot P L W r q n)).v := by
      simpa only [u,slot,lo_cp] using b
    exact eq ▸ b'
  obtain ⟨A,F,nr,pt,rf,fk⟩ := la
  obtain ⟨B,G,_,qt,rg,gk⟩ := lb
  obtain ⟨d,_,nd,ap⟩ := pt
  obtain ⟨d',_,nd',bq⟩ := qt
  have fg := trees.words.distinct u F G rf rg
  subst G
  have dec := trees.decode (active_mem ar) nr nd rf
  have eq := dec.2.2 A B k fk gk
  have ja : j.v ∈ d := (nd j.v).mpr (h.elim (fun h => .inr (congrArg N.v h)) (fun h => .inl h))
  have jb : j.v ∈ d' := (IU4103.succEq P.H nd nd') ▸ ja
  have ax := (IU4103.valPast ap).mpr ⟨ja,legal_read_old gp j.ok⟩
  have bx := (IU4103.valPast bq).mpr ⟨jb,legal_read_old gq j.ok⟩
  exact IU4103.unique (IU4103.typed dec.1 fk).1 ax (eq.symm ▸ bx)

/-- Every already-different pair stays in different physical nodes at
all depths beyond a witnessed separating prefix. -/
theorem same_tree_after_split {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega)
    {j n : N M} (h : j ≤ n) (diff : read M p j.v ≠ read M q j.v) :
    slot P L W r p n ≠ slot P L W r q n :=
  fun e => diff (prefix_slot_reflects trees ar lr gp gq h e)

theorem distinct_trees_disjoint {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r s : N M} (ar : active P r) (as' : active P s)
    (lr : IU4102.lim (rank P.I r)) (ls : IU4102.lim (rank P.I s))
    (diff : rank P.I r ≠ rank P.I s) {p q : M.obj}
    (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega) (n m : N M) :
    slot P L W r p n ≠ slot P L W s q m := by
  intro eq
  obtain ⟨_,_,nr,_,_,_⟩ := slot_locates trees ar lr gp n
  obtain ⟨_,_,ms,_,_,_⟩ := slot_locates trees as' ls gq m
  rw [←eq] at ms
  exact diff (trees.spaced.noOverlap _ _ _ _ _ (active_mem ar) (active_mem as') nr ms).1

/-- Simultaneous genuine separation of the old path roster on one
of the actual trees, using the one internally computed depth. -/
theorem frozen_same_tree_injective {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {paths : M.obj} {n old : N M} (gp : ∀ i : N M, i < n → IU4103.maps (read M paths i.v) M.omega M.omega)
    {i j d : N M} (hi : i < n) (hj : j < n) (diff : read M paths i.v ≠ read M paths j.v)
    (late : IU4101PathCutoff.pathCutoff paths n old ≤ d) :
    slot P L W r (read M paths i.v) d ≠ slot P L W r (read M paths j.v) d := by
  obtain ⟨k,kk,ne⟩ := (IU4101PathCutoff.reached_after_depth (old:=old)
    (fun l h => natural_graph_on (gp l h))).2 i j hi hj diff
  exact same_tree_after_split trees ar lr (gp i hi) (gp j hj) (.inr (tll kk late)) ne

end IU4101ContinuationSeparation
