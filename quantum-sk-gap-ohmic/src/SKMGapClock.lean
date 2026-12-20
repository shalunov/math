module
public import SKMFlowClock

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

variable {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ} {r₀ : ℝ}

theorem gap_response [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HeatFlow Γ β X α q g η) (hr : r₀ ∈ Set.Ico 0 q)
    (j : ∀ y ∈ Set.Ioo r₀ q, y ∉ lawSupport α) :
    deriv (g r₀) = printedEarlierMean Γ β X r₀ q (lawMass α r₀) := by
  rw [h.backward _ hr j]
  exact funext fun x => (gap_log_deriv hg hb X r₀ q (law_mass_unit _) x).deriv

theorem gap_clock [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HeatFlow Γ β X α q g η) (hq : q ≤ 1) (hr : r₀ ∈ Set.Ico 0 q)
    (j : ∀ y ∈ Set.Ioo r₀ q, y ∉ lawSupport α) :
    HasDerivWithinAt (momentAt g η)
      (β^2 * ∫ x, (deriv (printedEarlierMean Γ β X r₀ q (lawMass α r₀)) x)^2 ∂(η r₀).toMeasure)
      (Set.Ioi r₀) r₀ := by
  have e := moment_clock h (t:=r₀) ⟨hr.1,hr.2.le.trans hq⟩
  rw [clockRate,gap_response hg hb h hr j] at e
  exact HasDerivWithinAt.Ioi_of_Ioo hr.2
    (e.mono fun _ v => ⟨hr.1.trans v.1.le,v.2.le.trans hq⟩)

theorem gap_slope_l2 [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HeatFlow Γ β X α q g η) (hq : q ≤ 1) (hr : r₀ ∈ Set.Ico 0 q)
    (j : ∀ y ∈ Set.Ioo r₀ q, y ∉ lawSupport α) :
    MemLp (deriv (printedEarlierMean Γ β X r₀ q (lawMass α r₀))) 2 (η r₀).toMeasure := by
  rw [← gap_response hg hb h hr j]
  refine MemLp.of_bound (measurable_deriv _).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact h.curvature r₀ ⟨hr.1,hr.2.le.trans hq⟩ y

theorem heat_variance [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HeatFlow Γ β X α q g η) (hq : q ≤ 1) (hr : r₀ ∈ Set.Ico 0 q)
    (j : ∀ y ∈ Set.Ioo r₀ q, y ∉ lawSupport α) :
    let V := fun x => Var[printedTerminalMean Γ β X q; gapKernel Γ β X r₀ q (lawMass α r₀) x]
    Integrable V (η r₀).toMeasure ∧
      (∫ x, V x ∂(η r₀).toMeasure) = momentAt g η q - momentAt g η r₀ := by
  intro V
  let f := printedTerminalMean Γ β X q
  let ν := gapKernel Γ β X r₀ q (lawMass α r₀)
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    fun y => (original_terminal_mean_derivative hg hb X q y).continuousAt
  have F (y : ℝ) : |f y| ≤ 1 := (printed_terminal_mean_strict hg hb X q y).le
  have c2 : Continuous (fun y => f y ^ 2) := cf.pow 2
  have F2 (y : ℝ) : |f y^2| ≤ 1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (F y)
  have e (x : ℝ) : V x = (∫ y, f y ^ 2 ∂ν x) - (deriv (g r₀) x)^2 := by
    have : IsProbabilityMeasure (ν x) := gap_kernel_prob hg hb X r₀ q measureReal_nonneg x
    have i : MemLp f 2 (ν x) := MemLp.of_bound cf.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (F y))
    rw [gap_response hg hb h hr j,← gap_kernel_mean]
    exact variance_eq_sub i
  have i := gap_kernel_int hg hb X r₀ q (law_mass_unit (α:=α) r₀).1 c2.measurable F2 (η r₀).toMeasure
  have b : Integrable (fun x => (deriv (g r₀) x)^2) (η r₀).toMeasure := by
    apply Integrable.of_bound ((measurable_deriv _).pow_const 2).aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_pow,gap_response hg hb h hr j,← gap_kernel_mean]
    have := gap_kernel_prob hg hb X r₀ q (law_mass_unit (α:=α) r₀).1 x
    apply pow_le_one₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (F y))).trans (by simp)
  rw [funext e]
  refine ⟨i.sub b,?_⟩
  rw [integral_sub i b,moment_terminal hg hb h ⟨le_rfl,hq⟩,h.forward _ hr j _ c2 F2]
  rfl

-- REPORTS
end SK
end
end
#check SK.gap_response
#print axioms SK.gap_response
#check SK.gap_clock
#print axioms SK.gap_clock
#check SK.gap_slope_l2
#print axioms SK.gap_slope_l2
#check SK.heat_variance
#print axioms SK.heat_variance
