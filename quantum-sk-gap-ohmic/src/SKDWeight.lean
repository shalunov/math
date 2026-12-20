module
public import SKDContact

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

def siteExponent (_hb : 0 < β) (D : Kern) (s y : ℝ) :=
  spinExp β ((β^2/2) • D) s y

def cavityW (Γ : ℝ) (hb : 0 < β) (D : Kern) (s y : ℝ) :=
  expoZ (freeLoops 1 Γ β) (siteExponent hb D s y)

def localPower (Γ : ℝ) (hb : 0 < β) (k : ℕ) (D : Kern) (s y : ℝ) :=
  ∫ p, (timeMean β 0 p)^k ∂thermalTilt Γ hb D s y

theorem site_exponent (hb : 0 < β) (D : Kern) (s y : ℝ) (p : History 1) :
    siteExponent hb D s y p = y*timeMean β 0 p +
      β^2/2 * inner ℝ (D - s • probeMark hb 0) (Qblock β p) := by
  rw [siteExponent,spinExp,real_inner_smul_left,inner_sub_left,real_inner_smul_left]
  have e : inner ℝ (probeMark hb 0) (Qblock β p) = timeMean β 0 p * timeMean β 0 p :=
    static_unit hb p p
  rw [e]; ring

theorem cavity_weight_one (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : positiveClock (D - s • probeMark hb 0)) (y : ℝ) :
    1 ≤ cavityW Γ hb D s y := by
  have := free_prob hg hb 1
  have t := tame_mul (tame_const y) (mean_tame (n:=1) β 0)
  have z := integral_mono (μ:=freeLoops 1 Γ β)
    (tame_int (tame_add t (tame_const 1)))
    (tame_int (tame_exp (spin_bounded β ((β^2/2) • D) s y))) (fun p => by
      change y * timeMean β 0 p + 1 ≤ Real.exp (siteExponent hb D s y p)
      rw [site_exponent]
      refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg (by positivity) ?_)))
      obtain ⟨u,r⟩ := one_rank β p
      rw [r,real_inner_comm]
      exact h.2 u)
  change (∫ p, y * timeMean β 0 p + 1 ∂freeLoops 1 Γ β) ≤ cavityW Γ hb D s y at z
  simpa only [integral_add (tame_int t) (integrable_const (1:ℝ)), integral_const_mul,
    free_centered hg hb,mul_zero,zero_add,integral_const,probReal_univ,one_smul] using z

theorem cavity_weight_max (hg : 0 ≤ Γ) (hb : 0 < β) (h : ‖D‖ ≤ 1)
    (a : 0 ≤ s) (y : ℝ) :
    cavityW Γ hb D s y ≤ Real.exp (β^2/2 + |y|) := by
  have := free_prob hg hb 1
  have b (p : History 1) : siteExponent hb D s y p ≤ β^2/2 + |y| := by
    have g : y * timeMean β 0 p ≤ |y| := (le_abs_self (y*timeMean β 0 p)).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mean_abs _ _ _))
    have k : inner ℝ D (Qblock β p) ≤ 1 :=
      (real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p)).trans h)
    rw [siteExponent,spinExp,real_inner_smul_left]
    linarith only [g,mul_le_of_le_one_right (show 0 ≤ β^2/2 by positivity) k,
      show 0 ≤ β^2*s/2 * (timeMean β 0 p)^2 by positivity]
  simpa [cavityW,expoZ,siteExponent] using integral_mono (μ:=freeLoops 1 Γ β)
    (tame_int (tame_exp (spin_bounded β ((β^2/2) • D) s y)))
    (integrable_const (Real.exp (β^2/2 + |y|))) (fun p => Real.exp_le_exp.mpr (b p))

theorem local_power_eval (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) (D : Kern) (s y : ℝ) :
    localPower Γ hb k D s y =
      (∫ p, Real.exp (siteExponent hb D s y p) * (timeMean β 0 p)^k ∂freeLoops 1 Γ β) /
        cavityW Γ hb D s y := by
  have := free_prob hg hb 1
  rw [localPower,thermal_identification hg,conditionalSite,exact_mark,reweight_int (spin_bounded ..)]
  rfl

theorem time_power_cap (β : ℝ) (k : ℕ) (p : History 1) : |(timeMean β 0 p)^k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (mean_abs ..)

theorem local_power_cap (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) (D : Kern) (s y : ℝ) :
    |localPower Γ hb k D s y| ≤ 1 := by
  have := free_prob hg hb 1
  rw [local_power_eval hg]
  exact expo_bound (spin_bounded ..) ⟨(mean_tame β 0).1.pow_const k,1,time_power_cap β k⟩
    (time_power_cap β k)

-- REPORTS
end SK
end
end
#check SK.site_exponent
#print axioms SK.site_exponent
#check SK.cavity_weight_one
#print axioms SK.cavity_weight_one
#check SK.cavity_weight_max
#print axioms SK.cavity_weight_max
#check SK.local_power_eval
#print axioms SK.local_power_eval
#check SK.time_power_cap
#print axioms SK.time_power_cap
#check SK.local_power_cap
#print axioms SK.local_power_cap
