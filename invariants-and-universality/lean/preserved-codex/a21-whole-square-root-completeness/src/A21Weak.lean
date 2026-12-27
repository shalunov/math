import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open Set MeasureTheory
open scoped ENNReal symmDiff
noncomputable section
namespace A21Weak

variable {X : Type*} [MeasurableSpace X]

def liftTag (i : Fin 4) (x : X) : Fin 4 × X := (i,x)
def slice (A : Set (Fin 4 × X)) (i : Fin 4) := liftTag i ⁻¹' A
def skew (p : Fin 4 → Fin 4) (f : Fin 4 → X → X) (z : Fin 4 × X) :=
  (p z.1, f z.1 z.2)
def law (μ : Measure X) : Measure (Fin 4 × X) :=
  Measure.sum (fun i => (4 : ℝ≥0∞)⁻¹ • μ.map (liftTag i))

theorem tag_eval (μ : Measure X) {A : Set (Fin 4 × X)} (hA : MeasurableSet A) :
    law μ A = ∑' i : Fin 4, (4 : ℝ≥0∞)⁻¹ * μ (slice A i) := by
  unfold law
  rw [Measure.sum_apply _ hA]
  congr 1
  funext i
  have hi : Measurable (liftTag (X := X) i) := measurable_const.prodMk measurable_id
  simp [Measure.smul_apply, Measure.map_apply hi hA, slice]

theorem tag_error (μ : Measure X) (p : Fin 4 → Fin 4) (f g : Fin 4 → X → X)
    {A : Set (Fin 4 × X)} (hf : MeasurableSet (skew p f ⁻¹' A))
    (hg : MeasurableSet (skew p g ⁻¹' A)) :
    law μ ((skew p f ⁻¹' A) ∆ (skew p g ⁻¹' A)) =
      ∑' i : Fin 4, (4 : ℝ≥0∞)⁻¹ * μ
        ((f i ⁻¹' slice A (p i)) ∆ (g i ⁻¹' slice A (p i))) := by
  rw [tag_eval μ (hf.symmDiff hg)]
  rfl

theorem radius_error [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) {K : Set X} (hK : IsClosed K) {r : ℝ}
    (hd : ∀ x, dist (f x) (g x) ≤ r) :
    μ ((f ⁻¹' K) ∆ (g ⁻¹' K)) ≤
      μ (Metric.cthickening r K \ K) + μ (Metric.cthickening r K \ K) := by
  let D := Metric.cthickening r K \ K
  have hD : MeasurableSet D := Metric.isClosed_cthickening.measurableSet.diff hK.measurableSet
  have hfg : (f ⁻¹' K) \ (g ⁻¹' K) ⊆ g ⁻¹' D := by
    intro x hx
    exact ⟨Metric.mem_cthickening_of_dist_le (g x) (f x) r K hx.1
      (by simpa only [dist_comm] using hd x), hx.2⟩
  have hgf : (g ⁻¹' K) \ (f ⁻¹' K) ⊆ f ⁻¹' D := by
    intro x hx
    exact ⟨Metric.mem_cthickening_of_dist_le (f x) (g x) r K hx.1 (hd x), hx.2⟩
  rw [Set.symmDiff_def]
  calc
    _ ≤ μ (g ⁻¹' D) + μ (f ⁻¹' D) :=
      (measure_union_le _ _).trans (add_le_add (measure_mono hfg) (measure_mono hgf))
    _ = μ D + μ D := by rw [hf.measure_preimage hD.nullMeasurableSet, hg.measure_preimage hD.nullMeasurableSet]

end A21Weak

