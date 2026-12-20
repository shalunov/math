module
public import SKMBackward

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

def momentAt (g : ℝ → ℝ → ℝ) (η : ℝ → ProbabilityMeasure ℝ) (t : ℝ) :=
  ∫ x, (deriv (g t) x)^2 ∂(η t).toMeasure

def clockRate (β : ℝ) (g : ℝ → ℝ → ℝ) (η : ℝ → ProbabilityMeasure ℝ) (t : ℝ) :=
  β^2 * ∫ x, (deriv (deriv (g t)) x)^2 ∂(η t).toMeasure

def lawMass (α : Measure ↥Band) (r : ℝ) := α.real {y | y.val ≤ r}

theorem law_mass_unit [IsProbabilityMeasure α] (y : ℝ) :
    lawMass α y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

structure HeatFlow (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (q : ℝ)
    (g : ℝ → ℝ → ℝ) (η : ℝ → ProbabilityMeasure ℝ) : Prop where
  initial : (η 0).toMeasure = Measure.dirac 0
  unbiased : deriv (g 0) 0 = 0
  tail : ∀ t ∈ Set.Icc q 1, g t = terminalLog Γ β X t
  curvature : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y, |deriv (deriv (g t)) y| ≤ 1
  regular : Continuous (momentAt g η)
  rate : Continuous (clockRate β g η)
  bracket : ∀ t ∈ Set.Icc (0:ℝ) 1, momentAt g η t = ∫ x in (0:ℝ)..t, clockRate β g η x
  backward : ∀ r ∈ Set.Ico 0 q, (∀ y ∈ Set.Ioo r q, y ∉ lawSupport α) →
    g r = gapLog Γ β X r q (lawMass α r)
  forward : ∀ r ∈ Set.Ico 0 q, (∀ y ∈ Set.Ioo r q, y ∉ lawSupport α) →
    ∀ f : ℝ → ℝ, Continuous f → (∀ y, |f y| ≤ 1) →
      (∫ y, f y ∂(η q).toMeasure) =
      ∫ x, ∫ y, f y ∂gapKernel Γ β X r q (lawMass α r) x ∂(η r).toMeasure

variable {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ}

theorem moment_start (h : HeatFlow Γ β X α q g η) : momentAt g η 0 = 0 := by
  rw [momentAt,h.initial,integral_dirac,h.unbiased,zero_pow (by decide : 2 ≠ 0)]

theorem moment_terminal (hg : 0 ≤ Γ) (hb : 0 < β) (h : HeatFlow Γ β X α q g η)
    (p : t ∈ Set.Icc q 1) :
    momentAt g η t = ∫ y, (printedTerminalMean Γ β X t y)^2 ∂(η t).toMeasure := by
  rw [momentAt,h.tail t p,printed_response_eq hg hb]

theorem moment_clock (h : HeatFlow Γ β X α q g η) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (momentAt g η) (clockRate β g η t) (Set.Icc (0:ℝ) 1) t := by
  have e := intervalIntegral.integral_hasDerivAt_right (h.rate.intervalIntegrable 0 t)
    h.rate.stronglyMeasurable.stronglyMeasurableAtFilter h.rate.continuousAt
  exact e.hasDerivWithinAt.congr h.bracket (h.bracket _ ht)

theorem terminal_clock (hg : 0 ≤ Γ) (hb : 0 < β) (a : AdmissibleTop hb D α z)
    (h : HeatFlow Γ β X α z.val g η) :
    HasDerivWithinAt (momentAt g η)
      (β^2 * ∫ x, (deriv (printedTerminalMean Γ β X z.val) x)^2 ∂(η z.val).toMeasure)
      (lawSupport α ∩ Set.Iio z.val) z.val := by
  have e := (moment_clock h (support_unit a (support_top a))).mono
    (Set.inter_subset_left (t:=Set.Iio z.val) |>.trans (support_unit a))
  rw [clockRate,h.tail _ ⟨le_rfl,z.property.2⟩,printed_response_eq hg hb] at e
  exact e

-- REPORTS
end SK
end
end
#check SK.law_mass_unit
#print axioms SK.law_mass_unit
#check SK.moment_start
#print axioms SK.moment_start
#check SK.moment_terminal
#print axioms SK.moment_terminal
#check SK.moment_clock
#print axioms SK.moment_clock
#check SK.terminal_clock
#print axioms SK.terminal_clock
