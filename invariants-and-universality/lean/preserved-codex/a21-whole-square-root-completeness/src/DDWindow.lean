import DDReadAxis

/-! The reader looks at the reversed source word and its own cyclic
extension. Every good occurrence in the graph of the map is decoded
from the source word, independently of the target clock. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable {C : Code Letter} {x y : Tape Letter} {z : ℤ} {δ : ℝ}

variable (T : Trees) (e : Tolerances) {n t : ℕ}

def predicted (C : Code Letter) (δ : ℝ) (h : t+1 ≤ Variable.rank T n)
    (i : Fin (t+1)) (j : Row T n) :=
  readAxis T e δ h i (scan C (twisted T e n j))

theorem row_hit (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1))
    (j k : Row T n)
    (hs : inside C x z (twisted T e n j)) (ht : turns y z (twisted T e n k))
    (hm : ((wrong C x y z (DualGauge.angleAt T e n).q).card : ℝ) ≤
      (DualGauge.angleAt T e n).q*δ) :
    readAxis T e δ h i (scan C (twisted T e n j)) = high T h i k :=
  axis_correct T e hu hn h i _ k
    (fits_turn (size_twisted T e n j) (size_twisted T e n k) hs ht hm)

end ToralAbC.Nested.Descent.Shift.Paired
