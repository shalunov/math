import DDSilhouette

/-! Decode the native high digit of an arbitrary target cell from
predicted letters alone. Neither the target row nor its phase is an
argument of the decoder. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ} {δ : ℝ}

def high (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1)) (j : Row T n) : Fin (radix n) :=
  (split (prior n) (code T n j (i.castLE (h.trans (Nat.le_succ _))))).2

theorem high_eq (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1)) {j k : Row T n}
    (he : π T h j = π T h k) : high T h i j = high T h i k := by
  have ha := congrArg (expose T h) he
  rw [expose_row,expose_row] at ha
  exact congrArg (fun v => (split (prior n) v).2) (congrFun ha i)

def readAxis (δ : ℝ) (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1))
    (f : ℕ → Letter) : Fin (radix n) :=
  if he : ∃ j, fits (DualGauge.angleAt T e n).q δ (twisted T e n j) f then
    high T h i he.choose else ⟨0,by have := big n; omega⟩

theorem axis_correct (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1))
    (f : ℕ → Letter) (j : Row T n)
    (hf : fits (DualGauge.angleAt T e n).q δ (twisted T e n j) f) :
    readAxis T e δ h i f = high T h i j := by
  have he : ∃ j, fits (DualGauge.angleAt T e n).q δ (twisted T e n j) f := ⟨j,hf⟩
  rw [readAxis,dite_eq_left he]
  exact high_eq T h i (hu n hn h _ j f he.choose_spec hf)

theorem read_cell (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1)) (j : Row T (n+1))
    (c : (DualGauge.actual T e n).Cell) (z : (DualGauge.actual T e n).Time) :
    high T h i (older T e n j (finProdFinEquiv (c,z))) =
      (DualGauge.actual T e n).axis (Dual.tagged T (DualGauge.actual T e n)
        (code T (n+1) j) c) c (i.castLE (h.trans (Nat.le_succ _))) z := by
  rw [high,older_code]
  erw [DualGauge.at_cell T (DualGauge.actual T e n) (code T (n+1) j) c z]
  exact congrArg Prod.snd ((DualGauge.actual T e n).field
    (Dual.tagged T (DualGauge.actual T e n) (code T (n+1) j) c) c z (i.castLE (h.trans (Nat.le_succ _))))

end ToralAbC.Nested.Descent.Shift.Paired
