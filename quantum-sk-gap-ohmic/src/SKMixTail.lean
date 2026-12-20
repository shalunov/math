module
public import SKFilmTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem expo_mean {f : P → ℝ} (a : Tame f) :
    Real.exp (∫ p, f p ∂μ) ≤ ∫ p, Real.exp (f p) ∂μ := by
  apply (Real.le_log_iff_exp_le (expo_pos (μ:=μ) a)).mp
  simpa [expoE,expoZ] using expo_shift_lower (μ:=μ) (tame_const 0) a

theorem mix_tail {f : P → T → ℝ} (a : Tame (Function.uncurry f)) {b : ℝ}
    (h : ∀ᵐ t ∂ν, (∫ p, Real.exp (f p t) ∂μ) ≤ b) :
    (∫ p, Real.exp (∫ t, f p t ∂ν) ∂μ) ≤ b := by
  have u := tame_exp a
  have i := tame_int (μ:=μ) (tame_exp (tame_avg a ν))
  have j := tame_int (μ:=μ) (tame_avg u ν)
  refine (integral_mono i j (fun p => expo_mean (μ:=ν) (tame_row a p))).trans ?_
  change (∫ p, ∫ t, Real.exp (f p t) ∂ν ∂μ) ≤ b
  rw [integral_integral_swap (f:=fun p t => Real.exp (f p t)) (tame_int u)]
  exact (integral_mono_ae (tame_int (tame_avg (tame_swap u) μ)) (integrable_const b)
    h).trans_eq (by simp)

theorem exp_either {f g h : P → ℝ} {b : ℝ}
    (hf : Tame f) (hg : Tame g) (hh : Tame h) (r : ∀ p, f p ≤ g p ∨ f p ≤ h p)
    (u : (∫ p, Real.exp (g p) ∂μ) ≤ b) (v : (∫ p, Real.exp (h p) ∂μ) ≤ b) :
    (∫ p, Real.exp (f p) ∂μ) ≤ 2*b := by
  have e := tame_exp hg
  have k := tame_exp hh
  refine (integral_mono (tame_int (μ:=μ) (tame_exp hf)) (tame_int (tame_add e k))
    (fun p => ?_)).trans ?_
  · rcases r p with a|a
    · exact (Real.exp_le_exp.mpr a).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr a).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [integral_add (tame_int e) (tame_int k),two_mul]
  exact add_le_add u v

-- REPORTS
end SK
end
end
#check SK.expo_mean
#print axioms SK.expo_mean
#check SK.mix_tail
#print axioms SK.mix_tail
#check SK.exp_either
#print axioms SK.exp_either
