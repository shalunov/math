import FirstJump.Coding.Degree

/-! First-jump coding schedule, concrete tape branch.
The oracle for the upper reduction and the entire schedule are chosen
before x and R. `Good` is a proved conclusion. The exact signed conditioning
API is `conditioned`, with `prefix_reads` for outer cylinders. -/
open MeasureTheory
open Filter (Tendsto atTop)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe actualDegree)
open scoped Topology
noncomputable section
namespace FirstJump.Coding

theorem coding {H : Field} (h : Bounds H) :
    ∃ (S : Schedule) (b : Tape),
      Good H S ∧
      (∀ d, Continuous (fun p : Tape × Tape => vd S d p.1 p.2) ∧
        (Set.range (fun p : Tape × Tape => vd S d p.1 p.2)).Finite) ∧
      Continuous (fun p : Tape × Tape => v S p.1 p.2) ∧
      (∀ x R, Tendsto (fun d => vd S d x R) atTop (𝓝 (v S x R))) ∧
      (∀ x, ActualTuringLe b x → ∀ R,
        actualDegree (v S x R) = actualDegree (join (x,R))) ∧
      (∀ d n, 1 ≤ n → ∑ E ∈ states S d, drift H S n d E ≤ (1/2:ℝ)^d) ∧
      (∀ n, 1 ≤ n → Summable (fun d => ∑ E ∈ states S d, drift H S n d E)) ∧
      (∀ d x r (W : Tape → ℝ), Reads (pos S d) W → ∀ F : Tape → ℝ,
        (∫ t, W t * (F (vd S (d+1) x (join (r,t))) - F (vd S d x (join (r,t)))) ∂fairHaar) =
          ∫ t, W t * changeAt S d F (current S d x (join (r,t))) ∂fairHaar) := by
  obtain ⟨S, good⟩ := schedule_exists h
  obtain ⟨b, deg⟩ := degree S
  exact ⟨S, b, good, fun d => ⟨continuous_vd S d, finite_vd S d⟩, continuous_v S,
    tendsto_vd S, deg, good.drift_le, good.summable, fun d x r _ => conditioned S d x r⟩

end FirstJump.Coding
