module
public import SKMContact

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

def gapKernel (Γ β : ℝ) (X : Kern) (r q d x : ℝ) :=
  terminalHeatLaw (lastVarianceClock β r q) (fun y => d * printedScalarTerminal Γ β X q y) x

theorem gap_kernel_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (r q : ℝ)
    (hd : 0 ≤ d) (x : ℝ) : IsProbabilityMeasure (gapKernel Γ β X r q d x) := by
  have := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have c : Continuous (printedScalarTerminal Γ β X q) :=
    continuous_iff_continuousAt.mpr fun y => (scalar_terminal_actual_mean hg hb X q y).continuousAt
  apply terminalHeat_probability (measurable_const.mul c.measurable)
    (d*(B+|β^2*q|/2)) d hd
  intro y
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (terminal_value_upper (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*q) y) hd

theorem shifted_integral_meas {f : ℝ → ℝ} (hf : Measurable f) (v : ℝ≥0) :
    Measurable (fun x => ∫ y, f y ∂gaussianReal x v) := by
  have e (x : ℝ) : (∫ y, f y ∂gaussianReal x v) =
      ∫ y, f (x+y) ∂gaussianReal 0 v := by
    have h := integral_map (μ:=gaussianReal 0 v) (f:=f)
      (show Measurable (fun y : ℝ => x+y) by fun_prop).aemeasurable hf.aestronglyMeasurable
    rw [gaussianReal_map_const_add,zero_add] at h
    exact h
  simp_rw [e]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable

theorem gap_kernel_int (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (r q : ℝ) (hd : 0 ≤ d)
    {f : ℝ → ℝ} (hf : Measurable f) (u : ∀ y, |f y| ≤ 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x => ∫ y, f y ∂gapKernel Γ β X r q d x) μ := by
  have c : Continuous (printedScalarTerminal Γ β X q) :=
    continuous_iff_continuousAt.mpr fun y => (scalar_terminal_actual_mean hg hb X q y).continuousAt
  have m := (measurable_const (a:=d) |>.mul c.measurable).exp
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
  · simp only [gapKernel,terminalHeat_integral,tiltedStat]
    exact ((shifted_integral_meas (m.mul hf) _).div (shifted_integral_meas m _)).aestronglyMeasurable
  have := gap_kernel_prob hg hb X r q hd x
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
    (Real.norm_eq_abs _).trans_le (u y)) |>.trans (by simp)

theorem gap_kernel_mean (Γ β : ℝ) (X : Kern) (r q d x : ℝ) :
    (∫ y, printedTerminalMean Γ β X q y ∂gapKernel Γ β X r q d x) =
      printedEarlierMean Γ β X r q d x := by
  rw [gapKernel,terminalHeat_integral]
  rfl

-- REPORTS
end SK
end
end
#check SK.gap_kernel_prob
#print axioms SK.gap_kernel_prob
#check SK.shifted_integral_meas
#print axioms SK.shifted_integral_meas
#check SK.gap_kernel_int
#print axioms SK.gap_kernel_int
#check SK.gap_kernel_mean
#print axioms SK.gap_kernel_mean
