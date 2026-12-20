module
public import SKDWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

abbrev PointBias := Kern × ℝ × ℝ

def fieldPower (Γ : ℝ) (hb : 0 < β) (k : ℕ) (b : PointBias) :=
  localPower Γ hb k b.1 b.2.1 b.2.2

def fieldW (Γ : ℝ) (hb : 0 < β) (b : PointBias) :=
  cavityW Γ hb b.1 b.2.1 b.2.2

def fieldScore (hb : 0 < β) (b : PointBias) :=
  siteExponent hb b.1 b.2.1 b.2.2

theorem score_envelope (hb : 0 < β) (b : PointBias) (p : History 1) :
    fieldScore hb b p ≤ |b.2.2| + β^2/2 * ‖b.1 - b.2.1 • probeMark hb 0‖ := by
  rw [fieldScore,site_exponent]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (mean_abs ..)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p))

theorem score_average_cont (hg : 0 ≤ Γ) (hb : 0 < β) {f : History 1 → ℝ} (u : Tame f)
    (b : ∀ p, |f p| ≤ 1) :
    Continuous (fun w => ∫ p, Real.exp (fieldScore hb w p) * f p ∂freeLoops 1 Γ β) := by
  have := free_prob hg hb 1
  let B := fun w : PointBias => |w.2.2| + β^2/2 * ‖w.1 - w.2.1 • probeMark hb 0‖
  have v : Continuous B := by unfold B; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (B x+1))
    (.of_forall fun w => (tame_mul (tame_exp (spin_bounded ..)) u).1.aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [v.continuousAt.eventually (gt_mem_nhds
        (show B x < B x+1 by linarith))] with w hw
    refine .of_forall fun p => ?_
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (b _)).trans
      (Real.exp_le_exp.mpr ((score_envelope hb w p).trans hw.le))
  refine .of_forall fun p => ?_
  have c : Continuous (fun w => Real.exp (fieldScore hb w p) * f p) := by
    unfold fieldScore siteExponent spinExp
    fun_prop
  exact c.continuousAt.tendsto

theorem fieldW_cont (hg : 0 ≤ Γ) (hb : 0 < β) : Continuous (fieldW Γ hb) := by
  have h := score_average_cont hg hb (tame_const 1) (by simp)
  simp only [mul_one] at h
  exact h

theorem power_cont (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) : Continuous (fieldPower Γ hb k) := by
  have := free_prob hg hb 1
  unfold fieldPower
  simp_rw [local_power_eval hg]
  exact (score_average_cont hg hb ⟨(mean_tame β 0).1.pow_const k,1,time_power_cap β k⟩
      (time_power_cap β k)).div (fieldW_cont hg hb)
      (fun z => (expo_pos (μ:=freeLoops 1 Γ β) (spin_bounded ..)).ne')

-- REPORTS
end SK
end
end
#check SK.score_envelope
#print axioms SK.score_envelope
#check SK.score_average_cont
#print axioms SK.score_average_cont
#check SK.fieldW_cont
#print axioms SK.fieldW_cont
#check SK.power_cont
#print axioms SK.power_cont
