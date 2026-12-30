import FirstJump.Majorants.Events
import FirstJump.Majorants.Prefixes

/-!
# First jump, Lemma major

Entry point for a countable sequence of rows indexed by (program, cylinder, level).
The measure parameter can be instantiated directly by the monograph's fairHaar.
The parameter type is definitionally RR.Cube.Point. No shifted name or enumeration
convention is fixed in this module.
-/
noncomputable section
namespace FirstJump.Majorants
open Set MeasureTheory ProbabilityTheory

local notation "T" => (ℕ → Bool)

variable {ι D : Type} (μ : Measure T) (cyl : D → Set T)
  (C : ι → Set T) (level : ι → ℕ) (run : ι → ℕ → Input T T → Option D)

/-- B is an actual conditional section measure, with u the proposed output tape. -/
def trimmedB (i : ι) : ((T × Cube) × T × T) → ℝ :=
  sectionProb (cond μ (C i)) (event μ cyl (run i) ((2:ℝ)⁻¹ ^ level i))

variable [IsProbabilityMeasure μ]

/-- On regular successful runs the clipped event is exactly the raw open row. -/
theorem trimmedB_eq (i : ι) (z : T × Cube) (m : T)
    (good : Set T) (hr : ∀ s ∈ good, ∀ k, ∃ d, run i k (z,m,s) = some d)
    (hm : ∀ s ∈ good, μ.real (Trim.raw cyl (run i) (z,m,s)) ≤ (2:ℝ)⁻¹ ^ level i)
    (u : T) :
    {s | s ∈ good ∧ ((z,(m,u)),s) ∈ event μ cyl (run i) ((2:ℝ)⁻¹ ^ level i)} =
      {s | s ∈ good ∧ u ∈ Trim.raw cyl (run i) (z,m,s)} := by
  ext s
  exact and_congr_right fun hs => Set.ext_iff.mp
    (event_eq μ cyl (run i) (hr s hs) (hm s hs)) u

/-- The whole analytic package on pairs of tapes, simultaneously for all rows.
A missing proposal blocks that simulation, while a witnessed empty proposal
leaves the simulation live. All means and upper bounds refer to the same H. -/
theorem tape_majorants [Countable ι]
    (hC : ∀ i, μ (C i) ≠ 0) (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ i n d, IsOpen {y | run i n y = some d}) :
    (∀ i, LowerSemicontinuous (trimmedB μ cyl C level run i)) ∧
    (∀ i a, trimmedB μ cyl C level run i a ∈ Icc 0 1) ∧
    (∀ i z m, (∫ u, trimmedB μ cyl C level run i (z,m,u) ∂μ) ≤ (2:ℝ)⁻¹ ^ level i) ∧
    Nonempty (Family (μ.prod μ) (fun i => (2:ℝ)⁻¹ ^ level i) (trimmedB μ cyl C level run)) := by
  let _ : ∀ i, IsProbabilityMeasure (cond μ (C i)) := fun i => cond_isProbabilityMeasure (hC i)
  have h (i : ι) := event_bounds μ (cond μ (C i)) cyl (run i)
    (c := (2:ℝ)⁻¹ ^ level i) (by positivity) ho (hw i)
  exact ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2,
    major_trimmed μ cyl C hC level ho run hw⟩

end FirstJump.Majorants

