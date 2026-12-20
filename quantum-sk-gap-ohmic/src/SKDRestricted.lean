module
public import SKDPay
public import SKDNormalize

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

variable {U : Set P}
theorem first_pay_weighted (u : usableWeight μ f) (c : MeasurableSet U)
    (t : Tame g) :
    letI := weight_normalized u
    (∫ z in U, f z ∂μ) * (∫ z, firstPay U g z ∂iidStream (weightedDraw μ f)
      ) = ∫ z in U, f z * g z ∂μ := by
  have := weight_normalized u
  have h := pay_integral (weightedDraw μ f) c t
  rw [← integral_indicator c,weight_integral u,weight_set u c,div_mul_eq_mul_div,
    div_left_inj' (zero_lt_one.trans_le (weight_mass u)).ne'] at h
  conv_rhs => rw [← integral_indicator c]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  by_cases v : z ∈ U <;> simp [v]

theorem hit_exists (μ : Measure P) [IsProbabilityMeasure μ] (c : MeasurableSet U)
    (h : 0 < μ.real U) : ∀ᵐ z ∂iidStream μ, ∃ k, z k ∈ U := by
  have a := pay_integral μ c (tame_const 1)
  rw [setIntegral_const,smul_eq_mul,mul_one] at a
  have b := mul_left_cancel₀ h.ne' (a.trans (mul_one _).symm)
  have g : ∀ z, 0 ≤ 1 - firstPay U (fun _ => 1) z := by
    intro z
    unfold firstPay
    split <;> norm_num
  have e := tame_int (μ:=iidStream μ) (pay_tame c (tame_const 1))
  have w := (integral_eq_zero_iff_of_nonneg g ((integrable_const (1:ℝ)).sub e)).mp
    (by rw [integral_sub (integrable_const _) e,b];simp)
  filter_upwards [w] with z hz
  by_contra j
  simp [firstPay,j] at hz

theorem weighted_lane (u : usableWeight μ f) (c : MeasurableSet U) (h : 0 < μ.real U)
    (t : Tame g) (a : ∀ x, 0 ≤ g x) :
    letI := weight_normalized u
    (∫ z, firstPay U g z ∂iidStream (weightedDraw μ f)) ≤
      (∫ z in U, f z * g z ∂μ) / μ.real U := by
  have := weight_normalized u
  have b (z) : 0 ≤ firstPay U g z := by unfold firstPay;split;exact a _;exact le_rfl
  rw [le_div_iff₀ h,mul_comm]
  exact (mul_le_mul_of_nonneg_right (weight_denominator u U)
    (integral_nonneg b)).trans_eq (first_pay_weighted u c t)

-- REPORTS
end SK
end
end
#check SK.first_pay_weighted
#print axioms SK.first_pay_weighted
#check SK.hit_exists
#print axioms SK.hit_exists
#check SK.weighted_lane
#print axioms SK.weighted_lane
