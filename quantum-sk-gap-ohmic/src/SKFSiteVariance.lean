module
public import SKFDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


open ScalarCascade

theorem conditional_moment (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) (k : ℕ) :
    (∫ p, timeMean β 0 p ^ k ∂conditionalSite Γ β X q y) =
    terminalMoment (freeLoops 1 Γ β) (timeMean β 0) (localMark β X) (β^2*q) k y /
    terminalMass (freeLoops 1 Γ β) (timeMean β 0) (localMark β X) (β^2*q) y := by
  have := free_prob hg hb 1
  rw [conditionalSite,reweight_int (spin_bounded ..)]
  have h (p : History 1) : spinExp β X q y p =
      y*timeMean β 0 p + localMark β X p - β^2*q*timeMean β 0 p^2/2 := by
    rw [spinExp,localMark,Nat.cast_one]
    ring
  simp only [terminalMoment,terminalMass,expoZ,h]

theorem conditional_mean (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    (∫ p, timeMean β 0 p ∂conditionalSite Γ β X q y) = printedTerminalMean Γ β X q y := by
  simpa only [pow_one,printedTerminalMean,terminalMean] using conditional_moment hg hb X q y 1

theorem conditional_square (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    (∫ p, timeMean β 0 p ^ 2 ∂conditionalSite Γ β X q y) =
      testedSite Γ β X (probeMark hb 0) q y := by
  simp_rw [← at_one_site_static_probe hb]
  exact conditional_pair hg hb X _ _ _

theorem conditional_variance (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    deriv (printedTerminalMean Γ β X q) y =
    clockVar (conditionalSite Γ β X q y) (timeMean β 0) := by
  have := free_prob hg hb 1
  have := conditional_prob hg hb X q y
  obtain ⟨b,a⟩ := (local_tilt_tame β X 1).2
  have u := terminal_mean_deriv (μ:=freeLoops 1 Γ β) (mean_tame β (0:Fin 1)).1
    (local_tilt_tame β X 1).1 (mean_abs _ _) a (β^2*q) y
  rw [var_expand _ (mean_tame ..),conditional_mean hg hb,conditional_moment hg hb]
  exact u.deriv

theorem conditional_slope (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    deriv (printedTerminalMean Γ β X q) y =
    testedSite Γ β X (probeMark hb 0) q y - (printedTerminalMean Γ β X q y)^2 := by
  have := conditional_prob hg hb X q y
  rw [conditional_variance hg hb,var_expand _ (mean_tame ..),
    conditional_square hg hb,conditional_mean hg hb]

theorem strict_site_variance (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    0 < deriv (printedTerminalMean Γ β X q) y := by
  have := free_prob hg hb 1
  rw [conditional_variance hg hb,clockVar,conditional_mean hg hb,conditionalSite,
    reweight_int (spin_bounded ..)]
  apply div_pos _ (expo_pos (spin_bounded ..))
  have a := tame_sq (tame_sub (mean_tame β (0:Fin 1)) (tame_const (printedTerminalMean Γ β X q y)))
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (expo_int (spin_bounded ..) a)).mpr
  refine (free_loop_sign_atom Γ β false).trans_le (measure_mono ?_)
  intro p hp
  have h : timeMean β 0 p = 1 := hp
  have v := (abs_lt.mp (printed_terminal_mean_strict hg hb X q y)).2
  exact mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 (sub_ne_zero.mpr (v.trans_eq h.symm).ne'))

-- REPORTS
end SK
end
end
#check SK.conditional_moment
#print axioms SK.conditional_moment
#check SK.conditional_mean
#print axioms SK.conditional_mean
#check SK.conditional_square
#print axioms SK.conditional_square
#check SK.conditional_variance
#print axioms SK.conditional_variance
#check SK.conditional_slope
#print axioms SK.conditional_slope
#check SK.strict_site_variance
#print axioms SK.strict_site_variance
