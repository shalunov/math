/-
The cone-bounding theorem. The only determinacy call is the checked
Borel-game adapter, applied to the proved measurable payoff.
-/
import IU42Avoid
import IU42Concentration
import IUGameDet

open Set MeasureTheory IUA11.Game
open InvariantsUniversality.JPCube
set_option autoImplicit false
noncomputable section
namespace IUA42

namespace IntervalGame

theorem no_first {h : Tape → SeqNat} (hh : Measurable h) (hd : BoundedDiff h) :
    ¬ wins 0 (winSet h) := by
  rintro ⟨s,hs⟩
  obtain ⟨d,hd'⟩ := Round.concentration hh hd
  obtain ⟨e,he⟩ := against_degree s
  obtain ⟨a,ha,ha'⟩ := upper2 d e
  have hw (r : Tape) : Legal (against s (join a r)) ∧ ¬ Safe h (against s (join a r)) :=
    (hs _ (against_follows _ _)).mpr rfl
  obtain ⟨c,D,hD,hc⟩ := hd' a ha
  obtain ⟨r,hr,havoid⟩ := Prob.positive_meets hD (avoid_all (fun r => (hw r).1) c)
  exact (hw r).2 (safe_of_close hd (he a ha' r) (hc r hr) havoid)

end IntervalGame

/-- Cone bound for arbitrary Borel maps with bounded pointwise differences
between equivalent representatives. The bound is reducible to the base. -/
theorem cone_bound {h : Tape → SeqNat} (hh : Measurable h) (hd : BoundedDiff h) :
    ∃ d b, ComputableIn (bits d) b ∧ ∀ x, Red d x → ∃ N, ∀ m ≥ N, h x m ≤ b m := by
  have hw := IUA11.Game.determined (IntervalGame.winSet h) (IntervalGame.measurable_winSet hh)
  exact IntervalGame.bound_of_second hd (hw.resolve_left (IntervalGame.no_first hh hd))

end IUA42

#print axioms IUA42.cone_bound
