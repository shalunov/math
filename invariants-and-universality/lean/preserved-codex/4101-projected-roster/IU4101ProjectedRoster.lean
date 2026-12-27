import IU4101DistinctRows
import IU4101ContinuationDenseLean
import IU4101FrozenSplitTrial

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff IU4101PhysicalFreeze
open IU4101FreezeRoster IU4101FrozenAncestors IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101LateSlotsFresh IU4101PathPrefixTransport IU4101WholeRosterCutoff
open IU4101OrderedNumericWords IU4101ContinuationRoster IU4101LateRosterDock IU4101LimitLocation
open IU4101DistinctRows IU4101ExtractOldPaths IU4101ContinuationDenseLean IU4102.Native Classical
noncomputable section
namespace IU4101ProjectedRoster
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 150000000
set_option maxRecDepth 27000

abbrev Out (P : RawPlan M) (x : M.obj) (w : N M) (target : Bool) :=
  IU4101DistinctRows.pathRows P x w target

/-- The unchanged entire earlier freeze can be reused, but the
continuation run iterates over distinct old match pairs only.
As duplicate coded requests are not independent endpoints, project
them away before applying the genuine disjoint-track extension. -/
theorem projected_roster {P : RawPlan M} {L W V x v y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W V)
    {w k : N M} (old : ClosedShape P L W w)
    (rows : Rows P L W V (ranks P w) (traces P x w false) (traces P v w true) (lo (chosen P w)))
    (hy : M.mem y P.X)
    (rankSafe : ∀ a j d : N M, a < lo (touchedRanks w) → j < lo (chosen P w) → S k ≤ d →
      Safe (rank P.I (look (touchedRanks w) a))
        (rank P.I (rungIndex P L (ranked (ranks P w) j) d)))
    (separated : ∀ (z : M.obj) (t : Bool), (z = x ∧ t = false) ∨ (z = v ∧ t = true) →
      ∀ j l : N M, j < lo (chosen P w) → l < lo (chosen P w) →
      ranked (ranks P w) j = ranked (ranks P w) l →
      read M (traces P z w t) j.v ≠ read M (traces P z w t) l.v →
      slot P L W (ranked (ranks P w) j) (read M (traces P z w t) j.v) k ≠
        slot P L W (ranked (ranks P w) l) (read M (traces P z w t) l.v) k)
    (distinctSrc : ∀ j l : N M, j < l → l < len P w → ranked (rankRows P w) j = ranked (rankRows P w) l →
      read M (Out P x w false) j.v ≠ read M (Out P x w false) l.v)
    (agree : ∀ j l : N M, j < lo (chosen P w) → l < S k →
      read M (rawPath (rank P.I (ranked (ranks P w) j)) y (hi (hi (pairAt P w j)))) l.v =
      read M (rawPath (rank P.I (ranked (ranks P w) j)) v (hi (hi (pairAt P w j)))) l.v) :
    let ww := append w (freezeRoster P L W (ranks P w) (traces P x w false) (traces P v w true) (S k) (lo (chosen P w)))
    Roster P L W (rankRows P w) (Out P x w false) (Out P y w true) ww (S k) (len P w) := by
  let rr := rankRows P w
  let sx := Out P x w false
  let tv := Out P v w true
  let ty := Out P y w true
  have rp := actual_rows rows
  have newpaths (j : N M) (h : j < len P w) : IU4103.maps (read M ty j.v) M.omega M.omega := by
    change IU4103.maps (read M (IU4101DistinctRows.pathRows P y w true) j.v) M.omega M.omega
    rw [path_read P y w true h,← rank_read P w h]
    exact raw_limit_maps hy (rp.activeRanks j h) (rp.limitRanks j h) _
  have keep (j l : N M) (hj : j < len P w) (hl : l < S k) :
      read M (read M ty j.v) l.v = read M (read M tv j.v) l.v := by
    obtain ⟨a,ha,e,r,hpath⟩ := projection P w hj
    rw [← hpath y true,← hpath v true,trace_reads P y w true ha,trace_reads P v w true ha]
    have u := agree a l ha hl
    rw [rank_reads P w ha] at u
    exact u
  have retain (j d : N M) (hj : j < len P w) (hd : d < S k) :
      slot P L W (ranked rr j) (read M ty j.v) d =
        slot P L W (ranked rr j) (read M tv j.v) d :=
    (slot_iff_prefix_digits trees (rp.activeRanks j hj) (rp.limitRanks j hj)
      (newpaths j hj) (rp.moved j hj).1 d).mpr (fun i h => keep j i hj (llt h hd))
  refine ⟨?_,?_,?_,?_⟩
  · exact fun j hj => ⟨rp.activeRanks j hj,rp.limitRanks j hj,rp.source j hj,newpaths j hj⟩
  · intro j d hj hd
    obtain ⟨a,ha,e,r,hpath⟩ := projection P w hj
    change Meets _ (slot P L W (ranked rr j) (read M sx j.v) d) (slot P L W (ranked rr j) (read M ty j.v) d)
    rw [retain j d hj hd,← r,← hpath x false,← hpath v true]
    refine append_meets_iff.mpr (.inr ((roster_membership P L W (ranks P w) (traces P x w false)
      (traces P v w true) (S k) (lo (chosen P w)) _ _).mpr ⟨a,ha,d,?_,?_⟩))
    · exact (show lo (rowFreeze P L W (ranks P w) (traces P x w false) (traces P v w true) (S k) a) =
        S k from lo_tab _ _).symm ▸ hd
    · exact freeze_read P L W (ranked (ranks P w) a) _ _ hd
  · intro j d hj hd
    obtain ⟨a,ha,e,r,hpath⟩ := projection P w hj
    apply fresh_after_closed_freeze trees old rows hd (rp.activeRanks j hj) (rp.limitRanks j hj)
      (rp.source j hj) (newpaths j hj)
    intro i l meet
    obtain ⟨m,mw,e'⟩ := meet
    have es : lo (lo (look w m)) = lo i := by simpa only [lo_cp] using congrArg (fun u => lo (lo u)) e'
    have mr : m < lo (touchedRanks w) := (show lo (touchedRanks w) = lo w from lo_tab _ _).symm ▸ mw
    have f := (rankSafe m a d mr ha hd).1
    rw [touched_read w mw,es,r] at f
    rw [slot_ladder_label]
    exact f
  · intro j l d e jl ln kd ke
    have jn := IU823FO.trans jl ln
    obtain ⟨a,ha,ea,ra,ap⟩ := projection P w jn
    obtain ⟨b,hb,eb,rb,bp⟩ := projection P w ln
    have ar := rp.activeRanks j jn
    have lr := rp.limitRanks j jn
    have aq := rp.activeRanks l ln
    have lq := rp.limitRanks l ln
    change (slot P L W (ranked rr j) (read M sx j.v) d ≠ slot P L W (ranked rr l) (read M sx l.v) e) ∧
      (slot P L W (ranked rr j) (read M ty j.v) d ≠ slot P L W (ranked rr l) (read M ty l.v) e)
    by_cases equal : ranked rr j = ranked rr l
    · have distinct := distinctSrc j l jl ln equal
      have diffV : read M tv j.v ≠ read M tv l.v := by
        intro h
        apply distinct
        have m := rp.moved l ln
        rw [← equal,← h] at m
        exact moved_path_injective trees act ar lr (rp.source j jn) (rp.source l ln) (rp.moved j jn) m
      have eqr := ra.trans (equal.trans rb.symm)
      have oldX := separated x false (.inl ⟨rfl,rfl⟩) a b ha hb eqr (by rw [ap x false,bp x false]; exact distinct)
      have oldV := separated v true (.inr ⟨rfl,rfl⟩) a b ha hb eqr (by rw [ap v true,bp v true]; exact diffV)
      rw [ra,rb,ap x false,bp x false,← equal] at oldX
      rw [ra,rb,ap v true,bp v true,← equal] at oldV
      have newV : slot P L W (ranked rr j) (read M ty j.v) k ≠ slot P L W (ranked rr j) (read M ty l.v) k := by
        intro h
        apply oldV
        have g := retain l k ln (next k)
        rw [← equal] at g
        exact (retain j k jn (next k)).symm.trans (h.trans g)
      have sxm := rp.source l ln
      have tym := newpaths l ln
      rw [← equal]
      exact ⟨late_unequal trees ar lr (rp.source j jn) sxm (ll (le_of_lt (next k)) kd) oldX,
        late_unequal trees ar lr (newpaths j jn) tym (ll (le_of_lt (next k)) kd) newV⟩
    · have distinct : rank P.I (ranked rr j) ≠ rank P.I (ranked rr l) :=
        fun h => equal (N.ext (IU4103.unique P.index (h ▸ ar) aq))
      exact ⟨distinct_trees_disjoint trees ar aq lr lq distinct (rp.source j jn) (rp.source l ln) d e,
        distinct_trees_disjoint trees ar aq lr lq distinct (newpaths j jn) (newpaths l ln) d e⟩

end IU4101ProjectedRoster
