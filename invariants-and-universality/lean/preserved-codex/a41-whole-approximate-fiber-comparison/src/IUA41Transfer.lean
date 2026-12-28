import IUA41Presentation

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


variable {Z : Type} [MeasurableSpace Z]

theorem extend_measurable {s : Set Z} (hs : MeasurableSet s) {f : Z → ℝ}
    (h : Measurable fun z : s => f z) : Measurable (s.indicator f) := by
  have m := h.dite (g := fun _ => 0) measurable_const hs
  convert m using 1
  funext z
  by_cases hz : z ∈ s <;> simp [Set.indicator,hz]

namespace Search

variable {F G : Cantor → Cantor} {c : Cantor} {p : ℕ → Cantor → Degree → ℝ}
variable (B : Search Z F G c) (h : Approximate F G c p)
    {r : Cantor → Cantor} (mr : Measurable r) (hr : ∀ y ∈ reached F c, Over F c y (r y))

include hr in
theorem inv (z : Z) : Over F c (B.Y z) (r (B.Y z)) := hr _ (B.found z)

include hr in
theorem pair_ok (w : B.grid.active) :
    (r (B.Y w.val.1),B.attempt w.val.1 w.val.2) ∈ eligible F c := by
  have hw := B.over (z := w.val.1) (i := w.val.2) w.property
  have hx := B.inv hr w.val.1
  exact ⟨hx.1,hw.1,hw.2.trans hx.2.symm⟩

include h mr hr in
theorem read_active (n : ℕ) :
    Measurable (B.grid.active.indicator (fun w =>
      p n (r (B.Y w.1)) (B.grid.name w.1 w.2))) := by
  have ma : Measurable (fun w : Z × ℕ => B.attempt w.1 w.2) :=
    measurable_from_prod_countable_left B.attempt_measurable
  have mp : Measurable (fun w : B.grid.active =>
      (r (B.Y w.val.1), B.attempt w.val.1 w.val.2)) :=
    (((mr.comp B.measurable).comp measurable_fst).prodMk ma).comp measurable_subtype_coe
  apply extend_measurable B.grid.mactive
  exact (h.read n).comp (mp.subtype_mk (h := B.pair_ok hr))

include h mr hr in
def weights : B.grid.Weights where
  q n z := p n (r (B.Y z))
  prob n z := by
    have hx := B.inv hr z
    rw [B.range_eq,← fiber_same hx.2]
    exact h.prob n _ hx.1
  read := B.read_active h mr hr

include h in
/-- Transfer to the target family by a single chosen Borel inverse.
Only the hypothesis about F-equivalent pairs relates the choices. -/
theorem transfer :
    ∃ Q : B.grid.Weights, ∀ v w, actualDegree (B.Y v) = actualDegree (B.Y w) →
      Tendsto (fun n => variation (Q.q n v) (Q.q n w)) atTop (𝓝 0) := by
  obtain ⟨t,mt,ht⟩ := right_inverse B.fm B.aboveF
  refine ⟨B.weights h mt ht,fun v w he => ?_⟩
  have hv := B.inv ht v
  have hw := B.inv ht w
  exact h.agree _ _ hv.1 hw.1 (hv.2.trans (he.trans hw.2.symm))

end Search
end IUA41
