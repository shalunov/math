import DDTurns

/-! From small letter cost alone, on a displaced parent period, recover
a legal odd action at any prescribed inherited level. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ} {x y : Tape Letter} {a b : ℤ}

set_option maxHeartbeats 1200000 in
theorem one_period {δ : ℝ} {C : Code Letter}
    (hd : 0 < δ) (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n)
    (hs : short C (widthAt T e n)) (j k : Row T (n+1))
    (hx : occurs x a (twisted T e (n+1) j)) (hy : doubled y b (twisted T e (n+1) k))
    (hc : cover a b (widthAt T e (n+1)))
    (hl : 24 ≤ (ticksAt T e n:ℝ)*δ)
    (he : 576*cost C x y a (widthAt T e (n+1)) ≤ (widthAt T e (n+1):ℝ)*δ) :
    ∃ g, present T n t g ∧ parity g = 1 ∧ responds T h j k g := by
  obtain ⟨m,hm⟩ := cheap_turn T e he
  have hq : 0 < (period T e n:ℝ) := by exact_mod_cast period_pos T e n
  obtain ⟨hG,hN⟩ := many_addresses T e n
  obtain ⟨F,hF,hg⟩ := scarce (show 0 < (period T e n:ℝ)*δ/24 by positivity) hN
    (center T e n a b) (cellCost T e C x y a m) (fun _ => cost_nonneg _ _ _ _ _) hm
  have hround : Dual.roundAt T e h j k (fun _ _ => True) := by
    apply Dual.dense_evidence T (DualGauge.actual T e n) (t:=t) h _ _ hG F hF
    intro c hcf
    exact cheap_cell T e hd hu hn h hs j k hx hy hc m c (hg c hcf).1 hl (hg c hcf).2
  exact (Dual.round_read T e h (j:=j) (k:=k) (p:=fun _ _ => True) hround).1

end ToralAbC.Nested.Descent.Shift.Paired
