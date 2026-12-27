import DDPeriodic
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable [MeasurableSpace Letter] [BorelSpace Letter]
variable (T : Trees) (e : Tolerances)

def levels (j : ∀ n, Row T n) (n : ℕ) : ProbabilityMeasure (Tape Letter) :=
  rowLaw (twisted T e n (j n)) (by rw [size_twisted]; exact (DualGauge.angleAt T e n).pos)

theorem limit_law (j : ∀ n, Row T n) :
    ∃ μ : ProbabilityMeasure (Tape Letter), MeasurePreserving step (μ : Measure (Tape Letter)) (μ : Measure (Tape Letter)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (levels T e j ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨μ,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq
    (x:=levels T e j) (fun _ => mem_univ _)
  refine ⟨μ,⟨step_continuous.measurable,?_⟩,φ,hφ,ht⟩
  have hlim : Tendsto (levels T e j ∘ φ) atTop (𝓝 (μ.map step)) := by
    apply ((ProbabilityMeasure.continuous_map step_continuous).continuousAt.tendsto.comp ht).congr'
    exact Eventually.of_forall fun n => row_stationary (twisted T e (φ n) (j (φ n)))
      (by rw [size_twisted]; exact (DualGauge.angleAt T e _).pos)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim ht)

theorem open_limit_bound {μ : ProbabilityMeasure (Tape Letter)}
    {ν : ℕ → ProbabilityMeasure (Tape Letter)} (ht : Tendsto ν atTop (𝓝 μ))
    {S : Set (Tape Letter)} (hs : IsOpen S) {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ᶠ n in atTop, ((ν n : Measure _) S).toReal ≤ b) :
    ((μ : Measure _) S).toReal ≤ b := by
  rw [← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb]
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hs).trans
  apply liminf_le_of_le (by isBoundedDefault)
  exact fun a ha => by
    obtain ⟨i,hi,hi'⟩ := (ha.and hv).exists
    exact hi.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr hi')


end ToralAbC.Nested.Descent.Shift.Paired
