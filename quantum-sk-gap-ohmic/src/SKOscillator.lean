module
public import SKUnitMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

def oscillator (β w : ℝ) (y : ℝ × ℝ) := thermal β |β*y.1-β*y.2| |w|

def oscProbe (β : ℝ) (f : ℝ × ℝ → ℝ) (w : ℝ) := ∫ y, oscillator β w y * f y ∂clock2

theorem osc_joint (β : ℝ) : Continuous (Function.uncurry (oscillator β)) := by
  unfold Function.uncurry oscillator thermal
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem osc_bound (hb : 0 < β) : ∀ᵐ y ∂clock2, ∀ w, ‖oscillator β w y‖ ≤ 1 := by
  filter_upwards [ae_clock] with y hy
  intro w
  have a := thermal_unit hb (time_gap (clock_duration hb hy.1)
    (clock_duration hb hy.2)) (abs_nonneg w)
  rw [oscillator,Real.norm_eq_abs,abs_of_nonneg a.1]
  exact a.2

theorem osc_cont (hb : 0 < β) (hf : Integrable f clock2) :
    Continuous (oscProbe β f) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · exact Eventually.of_forall fun v =>
      ((((osc_joint β).comp (continuous_const (y := v) |>.prodMk continuous_id))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
  · exact Eventually.of_forall fun v => (osc_bound hb).mono fun y hy => by
      rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hy v)
  · exact hf.norm
  · exact Eventually.of_forall fun y => (((thermal_kernel_cont β |β*y.1-β*y.2|).comp
      continuous_abs).tendsto w).mul_const _

theorem profile_mem (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) :
    MemLp (unitProfile Γ hb z) 2 clock2 :=
  MemLp.of_bound (unit_cont hg hb z).aestronglyMeasurable 1
    ((unit_bound hg hz).mono fun _ e => (Real.norm_eq_abs _).le.trans e)

theorem osc_exchange (hb : 0 < β) (h : FoldedLaw β (profile Γ hb z) (ν : Measure ℝ))
    (mf : Measurable f) (hf : Integrable f clock2) :
    (∫ w, oscProbe β f w ∂(ν : Measure ℝ)) =
      ∫ y, unitProfile Γ hb z y * f y ∂clock2 := by
  have i : Integrable (Function.uncurry (fun w y => oscillator β w y * f y))
      ((ν : Measure ℝ).prod clock2) := by
    apply (hf.norm.comp_snd (ν : Measure ℝ)).mono'
      ((osc_joint β).measurable.mul (mf.comp measurable_snd)).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (osc_bound hb)] with p hp
    change ‖oscillator β p.1 p.2 * f p.2‖ ≤ ‖f p.2‖
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hp _)
  unfold oscProbe
  rw [integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards [ae_clock] with y hy
  rw [integral_mul_const,unitProfile,limitQ,
    h.value _ (time_gap (clock_duration hb hy.1) (clock_duration hb hy.2))]
  apply congrArg (· * f y)
  exact integral_congr_ae (h.support.mono fun w hw => by
    change thermal β |β*y.1-β*y.2| |w| = thermal β |β*y.1-β*y.2| w
    rw [abs_of_nonneg hw])

theorem osc_int (hb : 0 < β) (ν : SpectrumP) (hf : Integrable f clock2) :
    Integrable (oscProbe β f) (ν : Measure ℝ) := by
  apply Integrable.of_bound (osc_cont hb hf).aestronglyMeasurable (∫ y, ‖f y‖ ∂clock2)
  filter_upwards with w
  apply norm_integral_le_of_norm_le hf.norm
  filter_upwards [osc_bound hb] with y hy
  rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hy w)

-- REPORTS
end SK
end
end
#check SK.osc_joint
#print axioms SK.osc_joint
#check SK.osc_bound
#print axioms SK.osc_bound
#check SK.osc_cont
#print axioms SK.osc_cont
#check SK.profile_mem
#print axioms SK.profile_mem
#check SK.osc_exchange
#print axioms SK.osc_exchange
#check SK.osc_int
#print axioms SK.osc_int
