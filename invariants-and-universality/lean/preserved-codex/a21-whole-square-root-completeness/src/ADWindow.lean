import ADReadAxis

/-! The reader looks at the reversed source word and its own cyclic
extension. Every good occurrence in the graph of the map is decoded
from the source word, independently of the target clock. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical


def cyclic (w : List Letter) (i : ℤ) : Letter :=
  (w[(i % (w.length:ℤ)).toNat]?).getD (Sum.inr false)

def scan (C : Code Letter) (w : List Letter) (i : ℕ) : Letter :=
  C.run (fun j => cyclic w (j-1-i))

def inside (C : Code Letter) (x : Tape Letter) (z : ℤ) (w : List Letter) :=
  ∀ i : ℕ, i < w.length → ∀ j ∈ C.sites, x (j+(z-i)) = cyclic w (j-1-i)

def turns (y : Tape Letter) (z : ℤ) (w : List Letter) :=
  ∃ p < w.length, ∀ i : ℕ, i < w.length →
    w[phase w.length p i]? = some (y (-(z-i)))

def wrong (C : Code Letter) (x y : Tape Letter) (z : ℤ) (q : ℕ) :=
  (Finset.range q).filter (fun i : ℕ => errors C x y (z-i))

variable {C : Code Letter} {x y : Tape Letter} {z : ℤ} {q : ℕ} {w v : List Letter}
  {δ : ℝ}

theorem fits_turn (hw : w.length = q) (hv : v.length = q)
    (hs : inside C x z w) (ht : turns y z v)
    (hm : ((wrong C x y z q).card : ℝ) ≤ q*δ) :
    fits q δ v (scan C w) := by
  unfold turns at ht
  rw [hv] at ht
  obtain ⟨p,hp,hv'⟩ := ht
  refine ⟨p,hp,le_trans (Nat.cast_le.mpr (Finset.card_le_card (t:=wrong C x y z q) ?_)) hm⟩
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  have hil := Finset.mem_range.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  unfold errors
  rw [C.locality _ _ (hs i (hil.trans_eq hw.symm))]
  exact fun h => he ((hv' i hil).trans (congrArg some h.symm))

variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem row_hit (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1))
    (j k : Row T n)
    (hs : inside C x z (twisted T e n j)) (ht : turns y z (twisted T e n k))
    (hm : ((wrong C x y z (TraceGauge.angleAt T e n).q).card : ℝ) ≤
      (TraceGauge.angleAt T e n).q*δ) :
    readAxis T e δ h i (scan C (twisted T e n j)) = high T h i k :=
  axis_correct T e hu hn h i _ k
    (fits_turn (size_twisted T e n j) (size_twisted T e n k) hs ht hm)

end ToralAbC.Nested.Descent.Shift
