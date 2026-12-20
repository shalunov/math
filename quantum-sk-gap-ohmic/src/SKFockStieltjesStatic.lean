module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SKFock

open MeasureTheory Filter
open scoped Topology

noncomputable def zeroClock (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

theorem zeroClock_pos (n : ℕ) : 0 < zeroClock n := by unfold zeroClock; positivity

theorem zeroClock_tendsto : Tendsto zeroClock atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Static mass is the right limit at zero for a finite proper Stieltjes measure
supported on strictly positive frequencies. -/
theorem finite_stieltjes_at_zero (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ w ∂σ, 0 < w) :
    Tendsto (fun n => ∫ w, w^2/(w^2+zeroClock n) ∂σ) atTop (𝓝 (σ.real Set.univ)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := σ)
    (F := fun n (w : ℝ) => w^2/(w^2+zeroClock n)) (f := fun _ => (1 : ℝ))
    (fun _ : ℝ => (1 : ℝ))
    (fun n => (show Measurable (fun w : ℝ => w^2/(w^2+zeroClock n)) by fun_prop).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · simpa only [integral_const, smul_eq_mul, mul_one] using h
  · intro n
    have hclock := zeroClock_pos n
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
  · filter_upwards [hs] with w hw
    have hp : 0 < w^2 := by positivity
    have hd : Tendsto (fun n => w^2 + zeroClock n) atTop (𝓝 (w^2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add zeroClock_tendsto
    have hh := (tendsto_const_nhds (x := w^2)).div hd hp.ne'
    change Tendsto (fun n => w^2/(w^2+zeroClock n)) atTop (𝓝 (w^2/w^2)) at hh
    simpa only [div_self hp.ne'] using hh

theorem extend_stieltjes_at_zero (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ w ∂σ, 0 < w) (F : ℝ → ℝ)
    (hpos : ∀ x, 0 < x → F x = ∫ w, w^2/(w^2+x) ∂σ)
    (hzero : Tendsto (fun n => F (zeroClock n)) atTop (𝓝 (F 0))) :
    ∀ x, 0 ≤ x → F x = ∫ w, w^2/(w^2+x) ∂σ := by
  intro x hx
  rcases hx.eq_or_lt with h | h
  · subst x
    have hF : Tendsto (fun n => F (zeroClock n)) atTop (𝓝 (σ.real Set.univ)) :=
      (finite_stieltjes_at_zero σ hs).congr fun n => (hpos (zeroClock n) (zeroClock_pos n)).symm
    rw [tendsto_nhds_unique hzero hF]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂σ := by simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hs] with w hw
        symm
        rw [add_zero, div_self (by positivity : w^2 ≠ 0)]
  · exact hpos _ h

end SKFock

#print axioms SKFock.finite_stieltjes_at_zero
#print axioms SKFock.extend_stieltjes_at_zero
