import IU891InterleavedPayoff
import IU891HistoryKey

/-! Internal natural-move determinacy in the history presentation, on
    exactly the structure and ZF interpretation of IU891.ReverseZF. -/

open IU823FO IU823FO.Address Classical
open InvariantsUniversality
open InvariantsUniversality.Internal884
  (MapOn History Strategy edge edge_iff op_spec nat_sub Sub ZF Follows)
noncomputable section

namespace IU891.ReverseAD

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {M : Model.{u}} {r h a b : M.obj} {f p q : Fn M} {n i : N M}

open InvariantsUniversality.Internal884.Bind (deal deals first second moment divD)

variable {s : Fn M} {S₀ A W : M.obj} {t : Prop}

/-- The native response is forced by following the history strategy at
    the actual segment of the given play. No extension is selected. -/
theorem obey (hp : Inside p) (hq : Inside q) (g : Graph (deal p q) r)
    (table : ∀ h i, Seg (val M h) i h → edge S₀ h (reply t s h i).v)
    (follow : Follows t S₀ r) (n : N M) :
    if t then p n = s (cp n (history p q n))
    else q n = s (cp (cp n (history p q n)) (p n)) := by
  obtain ⟨h,gh⟩ := exists_seg (a:=deal p q) ⟨r,g⟩ (moment t n)
  have move := table h (moment t n) (seg_of_map (map_of_seg gh))
  rw [reply_at s hp hq gh] at move
  have actual := follow _ (moment t n).ok (moment_turn t n) h _
    (map_of_seg gh) (seg_sub gh g) move
  obtain ⟨j,d⟩ := (g _).mp (edge_mem.mp actual)
  obtain ⟨a,b⟩ := IU823FO.op_inj (M:=M) d
  have e : deal p q (moment t n) = s (key t p q n) :=
    (congrArg (deal p q) (N.ext a)).trans (N.ext b.symm)
  by_cases ht : t
  · simpa only [moment,key,ite_eq_left ht,first] using e
  · simpa only [moment,key,ite_eq_right ht,second] using e

theorem transport_win (e : ∀ z, M.mem z W ↔ wins_pair (M:=M) A z)
    (w : IU823FO.Wins M W t) : ∃ s₀, Internal884.Wins t A s₀ := by
  obtain ⟨s,hs,win⟩ := w
  obtain ⟨s₀,good,table⟩ := strategy_of_native t hs
  refine ⟨s₀,good,?_⟩
  intro r hr follow
  obtain ⟨hp,hq,g⟩ := split_play hr
  exact (payoff_iff e hp hq g).symm.trans (win _ _ hp hq (obey hp hq g table follow))

/-- The original history version of AD, with exactly the original
    universe, membership relation, natural numbers and internal play graphs. -/
theorem history_ad (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) :
    @InvariantsUniversality.Internal884.AD M.obj
      (IU891.ReverseZF.structureOf M) (IU891.ReverseZF.zf M) := by
  intro A _typed
  obtain ⟨W,e⟩ := pair_event (M:=M) A
  rcases ad W (pair_typed e) with firstWin | secondWin
  · exact Or.inl (transport_win e firstWin)
  · exact Or.inr (transport_win e secondWin)

end IU891.ReverseAD
