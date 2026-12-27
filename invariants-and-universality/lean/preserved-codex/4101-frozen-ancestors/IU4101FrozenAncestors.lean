import IU4101PhysicalFreeze
import IU4101PathCutoff

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101SingleMatching IU4101SingleTreeDock IU4101PhysicalFreeze IU4102.Native Classical
noncomputable section
namespace IU4101FrozenAncestors
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 69000000
set_option maxRecDepth 16000

theorem hit_read {P : RawPlan M} {L W : M.obj} {r c i j : N M} {p q : M.obj}
    (m : Meets (freeze P L W r p q c) i j) :
    ∃ k : N M, k < c ∧ slot P L W r p k = i ∧ slot P L W r q k = j := by
  obtain ⟨k,kl,read⟩ := m
  have kc : k < c := (show lo (freeze P L W r p q c) = c from lo_tab _ _) ▸ kl
  have e := (freeze_read P L W r p q kc).symm.trans read
  exact ⟨k,kc,by simpa only [lo_cp] using congrArg lo e,by simpa only [hi_cp] using congrArg hi e⟩

theorem active_slot {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (p : M.obj) (n : N M) :
    active P (lo (slot P L W r p n)) := by
  have ra := active_mem ar
  obtain ⟨j,nj⟩ := (trees.spaced.omegaSlots _ ra lr n.v).mpr n.ok
  have jP := trees.height.1 _ ra _ (ladderRankBelow trees.ladders nj)
  obtain ⟨i,ji⟩ := IU4103.total P.index jP
  let d : N M := ⟨i,(IU4103.typed P.index ji).2⟩
  have eq : rungIndex P L r n = d := by
    unfold rungIndex
    rw [rung_read trees.ladders nj]
    exact IU4101OrdinalAlphabet.rank_index_read ji
  rw [slot,lo_cp,eq]
  exact (active_read ji).2

theorem same_phys_slot {P : RawPlan M} {i j : N M} (ai : active P (lo i)) (aj : active P (lo j))
    (r : rank P.I (lo i) = rank P.I (lo j)) (s : (hi i).v = (hi j).v) : i = j := by
  have k : lo i = lo j := N.ext (IU4103.unique P.index (r ▸ ai) aj)
  calc
    i = cp (lo i) (hi i) := (IU4101DenseMixed.pair_split i).symm
    _ = cp (lo j) (hi j) := by rw [k,N.ext s]
    _ = j := IU4101DenseMixed.pair_split j

theorem original_succ (n : N M) : IU4102.succ n.v (S n).v := by
  intro x
  change M.mem x (M.sUnion (M.pair n.v (M.pair n.v n.v))) ↔ M.mem x n.v ∨ x = n.v
  rw [M.union_spec]
  constructor
  · rintro ⟨a,ha,hx⟩
    rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl hx
    · exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
  · rintro (hx|rfl)
    · exact ⟨n.v,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
    · exact ⟨M.pair n.v n.v,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- Every actual active parent of a demanded original slot is also
matched, with its right mate and both model-facing parent relations.
No separately chosen parent label can appear. -/
theorem every_actual_parent_frozen {P : RawPlan M} {L W U : M.obj} (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U) {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega)
    (move : MovedPath M.omega L W U (rank P.I r) p q) {c i j k : N M}
    (h : Meets (freeze P L W r p q c) i j)
    (ak : active P (lo k)) (pk : Parent P.a L W P.I i k) :
    ∃ l, Meets (freeze P L W r p q c) k l ∧ Parent P.a L W P.I j l := by
  obtain ⟨n,nc,rfl,rfl⟩ := hit_read h
  rcases casesN n with hn|⟨b,hn⟩
  · subst n
    have root : IU4102.void (0 : N M).v := fun x => M.empty_spec x
    exact (physicalRootHasNoParent trees.spaced (active_mem ar) root
      (slot_locates trees ar lr gp 0) ⟨_,_,pk⟩).elim
  · subst n
    have e := slot_parent trees ar lr gp b (original_succ b)
    have u := physicalParentUnique P.H trees.nats trees.ladders trees.spaced trees.words pk e
    have v : k = slot P L W r p b := same_phys_slot ak (active_slot trees ar lr p b) u.1 u.2
    obtain ⟨m,_,m'⟩ := (frozen_parent_closed trees act ar lr gp move c).2 b nc
    exact ⟨_,v.symm ▸ m,m'⟩

/-- After the quantitative freezing cutoff, none of the physical
continuation vertices can coincide with, or be adjacent in ordinal
rank to, any already occupied rank. -/
theorem continuation_no_incidence {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (roster old : N M)
    (act : ∀ i : N M, i < lo roster → active P (look roster i))
    {x : M.obj} {n i : N M} (hi : i < lo roster)
    (late : IU4101SafeRungCutoff.safeCutoff P L r roster old ≤ n) :
    IU4101SafeRungCutoff.Safe (rank P.I (look roster i)) (rank P.I (lo (slot P L W r x n))) := by
  simp only [slot,lo_cp]
  exact (IU4101SafeRungCutoff.safe_cutoff_exists ha lad diagram ar lr roster old act).2 i n hi late

end IU4101FrozenAncestors
