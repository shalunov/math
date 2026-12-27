import IU4101ContinuationRoster
import IU4101PathPrefixTransport
import IU4101WholeRosterCutoff

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff
open IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101LateSlotsFresh IU4101PathPrefixTransport IU4101WholeRosterCutoff
open IU4101OrderedNumericWords IU4101ContinuationRoster IU4102.Native Classical
noncomputable section
namespace IU4101LateRosterDock
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 130000000
set_option maxRecDepth 26000

theorem slot_ladder_label {P : RawPlan M} {L W p : M.obj} (r d : N M) :
    lo (slot P L W r p d) = rungIndex P L r d := by simp only [slot,lo_cp]

/-- The actual whole post-freeze suffix roster meets all geometric
preconditions automatically. The desired new paths may be arbitrary
beyond the frozen cutoff: actual finite-prefix agreement preserves
their separation, and no source or target late slot can have been
used by the ancestor-closed old freeze. -/
theorem actual_late_roster {P : RawPlan M}
    {L W U R X Old New : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {w n c : N M} (old : ClosedShape P L W w) (rows : Rows P L W U R X Old n)
    (newPaths : ∀ j : N M, j < n → IU4103.maps (read M New j.v) M.omega M.omega)
    (agree : ∀ j k : N M, j < n → k < c → read M (read M New j.v) k.v = read M (read M Old j.v) k.v)
    (rankSafe : ∀ a j d : N M, a < lo (touchedRanks w) → j < n → c ≤ d →
      Safe (rank P.I (look (touchedRanks w) a)) (rank P.I (rungIndex P L (ranked R j) d)))
    (distinctSrc : ∀ j k : N M, j < k → k < n → ranked R j = ranked R k →
      read M X j.v ≠ read M X k.v)
    (splitSrc : ∀ j k : N M, j < n → k < n → read M X j.v ≠ read M X k.v →
      ∃ h : N M, h < c ∧ read M (read M X j.v) h.v ≠ read M (read M X k.v) h.v)
    (splitOld : ∀ j k : N M, j < n → k < n → read M Old j.v ≠ read M Old k.v →
      ∃ h : N M, h < c ∧ read M (read M Old j.v) h.v ≠ read M (read M Old k.v) h.v) :
    Roster P L W R X New (append w (freezeRoster P L W R X Old c n)) c n := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j jn
    exact ⟨rows.activeRanks j jn,rows.limitRanks j jn,rows.source j jn,newPaths j jn⟩
  · intro j k jn kc
    have e : slot P L W (ranked R j) (read M New j.v) k =
        slot P L W (ranked R j) (read M Old j.v) k :=
      (slot_iff_prefix_digits trees (rows.activeRanks j jn) (rows.limitRanks j jn)
        (newPaths j jn) (rows.moved j jn).1 k).mpr (fun m mk => agree j m jn (llt mk kc))
    rw [e]
    apply append_meets_iff.mpr
    apply Or.inr
    apply (roster_membership P L W R X Old c n _ _).mpr
    refine ⟨j,jn,k,?_,freeze_read P L W (ranked R j) _ _ kc⟩
    exact (show lo (rowFreeze P L W R X Old c j) = c from lo_tab _ _).symm ▸ kc
  · intro j d jn ld
    apply fresh_after_closed_freeze trees old rows ld (rows.activeRanks j jn) (rows.limitRanks j jn)
      (rows.source j jn) (newPaths j jn)
    intro i k ik
    obtain ⟨a,aw,md⟩ := ik
    have eq : lo (lo (look w a)) = lo i := by simpa only [lo_cp] using congrArg (fun v => lo (lo v)) md
    have ht : a < lo (touchedRanks w) := (show lo (touchedRanks w) = lo w from lo_tab _ _).symm ▸ aw
    have nc := (rankSafe a j d ht jn ld).1
    rw [touched_read w aw,eq] at nc
    rw [slot_ladder_label]
    exact nc
  · intro j k d e jk kn ld le
    have jn := IU823FO.trans jk kn
    have aj := rows.activeRanks j jn
    have lj := rows.limitRanks j jn
    have srcj := rows.source j jn
    have ak := rows.activeRanks k kn
    have lk := rows.limitRanks k kn
    have srck := rows.source k kn
    by_cases rankSame : ranked R j = ranked R k
    · have sx := distinctSrc j k jk kn rankSame
      have sy : read M Old j.v ≠ read M Old k.v := by
        intro e
        apply sx
        have b := rows.moved k kn
        rw [← rankSame,← e] at b
        exact moved_path_injective trees act aj lj srcj srck (rows.moved j jn) b
      obtain ⟨u,uc,ud⟩ := splitSrc j k jn kn sx
      obtain ⟨v,vc,vd⟩ := splitOld j k jn kn sy
      have yd : read M (read M New j.v) v.v ≠ read M (read M New k.v) v.v := by
        rw [agree j v jn vc,agree k v kn vc]
        exact vd
      constructor
      · intro e'
        have nd := overlapping_path_slot_depth trees aj ak lj lk srcj srck e'
        rw [← rankSame,← nd] at e'
        exact same_tree_after_split trees aj lj srcj srck (le_of_lt (tll uc ld)) ud e'
      · intro e'
        have nd := overlapping_path_slot_depth trees aj ak lj lk (newPaths j jn) (newPaths k kn) e'
        rw [← rankSame,← nd] at e'
        exact same_tree_after_split trees aj lj (newPaths j jn) (newPaths k kn)
          (le_of_lt (tll vc ld)) yd e'
    · have different : rank P.I (ranked R j) ≠ rank P.I (ranked R k) :=
        fun h => rankSame (N.ext (IU4103.unique P.index (h ▸ aj) ak))
      exact ⟨distinct_trees_disjoint trees aj ak lj lk different srcj srck d e,
        distinct_trees_disjoint trees aj ak lj lk different (newPaths j jn) (newPaths k kn) d e⟩

end IU4101LateRosterDock
