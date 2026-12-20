module
public import SKMGaussDiff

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

def gapLog (Γ β : ℝ) (X : Kern) (r q d x : ℝ) :=
  let ν := gaussianReal x (lastVarianceClock β r q)
  if d = 0 then ∫ y, terminalLog Γ β X q y ∂ν
  else Real.log (∫ y, Real.exp (d*terminalLog Γ β X q y) ∂ν) / d

set_option maxHeartbeats 900000 in
theorem gap_log_deriv (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (r q : ℝ)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (gapLog Γ β X r q d) (printedEarlierMean Γ β X r q d x) x := by
  let g := printedScalarTerminal Γ β X q
  let f := printedTerminalMean Γ β X q
  let v := lastVarianceClock β r q
  have c : Measurable g := (continuous_iff_continuousAt.mpr
    fun y => (scalar_terminal_actual_mean hg hb X q y).continuousAt).measurable
  have cf : Measurable f := (continuous_iff_continuousAt.mpr
    fun y => (original_terminal_mean_derivative hg hb X q y).continuousAt).measurable
  have a : Integrable (fun y => Real.exp (|g 0|+|y|)) (gaussianReal x v) := by
    simpa using exp_abs_const_integrable |g 0| 1 zero_le_one x v
  have b (y : ℝ) := (printed_terminal_mean_strict hg hb X q y).le
  have l (y : ℝ) : d*g y ≤ |g 0| + |y| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hd.1).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hd.2).trans (terminal_linear hg hb X q y))
  unfold gapLog
  simp only [printed_terminal_eq]
  by_cases h : d = 0
  · subst d
    simp only [ite_true,printedEarlierMean,tiltedStat,zero_mul,Real.exp_zero,one_mul,integral_const,
      probReal_univ,one_smul,div_one]
    refine gauss_diff v (C:=0) (scalar_terminal_actual_mean hg hb X q) cf (fun y =>
      (b y).trans (Real.one_le_exp_iff.mpr (by positivity))) x ?_
    apply a.mono' c.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact (terminal_linear hg hb X q y).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  simp only [if_neg h]
  let w := fun y => Real.exp (d*g y)
  have mw : Measurable w := (measurable_const.mul c).exp
  have iw : Integrable w (gaussianReal x v) := a.mono' mw.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,show |w y| = w y from Real.abs_exp _]
      exact Real.exp_le_exp.mpr (l y))
  have hD (y : ℝ) : HasDerivAt w (d * (w y * f y)) y := by
    have p := ((scalar_terminal_actual_mean hg hb X q y).const_mul d).exp
    convert p using 1
    change d * (w y * f y) = w y * (d * f y)
    ring
  have e := gauss_diff v (C:=|g 0|) hD (measurable_const.mul (mw.mul cf)) (fun y => by
    rw [abs_mul,abs_of_nonneg hd.1,abs_mul,show |w y| = w y from Real.abs_exp _]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hd.2).trans
      ((mul_le_of_le_one_right (Real.exp_pos _).le (b y)).trans (Real.exp_le_exp.mpr (l y)))) x iw
  have o : 0 < ∫ y, w y ∂gaussianReal x v := integral_exp_pos iw
  rw [integral_const_mul] at e
  convert (e.log o.ne').div_const d using 1 <;> try rfl
  change (∫ y, w y * f y ∂gaussianReal x v) / (∫ y, w y ∂gaussianReal x v) = _
  field_simp

-- REPORTS
end SK
end
end
#check SK.gap_log_deriv
#print axioms SK.gap_log_deriv
