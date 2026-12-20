module
public import SKFUnitTemperature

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


variable {w₀ : GridSpace β}

theorem residual_representative (hb : 0 < β)
    (d : unitProfile Γ hb w₀ =ᵐ[clock2] D) (q : ℝ) :
    (⇑(D - q • probeMark hb 0)) =ᵐ[clock2]
      (fun y => profile Γ hb w₀ |β*y.1-β*y.2| - q) := by
  filter_upwards [d,Lp.coeFn_sub D (q • probeMark hb 0),
    Lp.coeFn_smul q (probeMark hb 0),(osc_mem hb 0).coeFn_toLp] with y h a b c
  rw [a,Pi.sub_apply,b,Pi.smul_apply,← h]
  simp only [unitProfile,limitQ,probeMark,c,oscillator,abs_zero,thermal_zero,smul_eq_mul,mul_one]

theorem residual_exponent (hb : 0 < β)
    (d : unitProfile Γ hb w₀ =ᵐ[clock2] D) (q H : ℝ) (ξ : History 1) :
    spinExp β (shiftedMark (β^2/4) 0 D) q (β*H) ξ =
      H*(β * timeMean β 0 ξ) + β^2/2 * (∫ y,
        (profile Γ hb w₀ |β*y.1-β*y.2| - q) *
          (spin ξ 0 (β*y.1) * spin ξ 0 (β*y.2)) ∂clock2) := by
  have e : inner ℝ (D - q • probeMark hb 0) (Qblock β ξ) = ∫ y,
        (profile Γ hb w₀ |β*y.1-β*y.2| - q) *
          (spin ξ 0 (β*y.1) * spin ξ 0 (β*y.2)) ∂clock2 := by
    rw [test_repr]
    apply integral_congr_ae
    filter_upwards [residual_representative hb d q] with y h
    rw [h]
    simp [crossQ,overlap,spin]
  rw [← e,spinExp,shiftedMark,zero_add,real_inner_smul_left,inner_sub_left,
    real_inner_smul_left,at_one_site_static_probe]
  ring

theorem physical_small_field_sign (hg : 0 ≤ Γ) (hb : 0 < β) (j : GridGood Γ hb w₀)
    (h : Γ*β ≤ Real.exp (-(β^2))) (b : Real.exp (-(β^2)) < 1-q) :
    ∀ t ∈ Set.Icc 0 β, 0 < profile Γ hb w₀ t - q := by
  intro t ht
  linarith [grid_profile_floor hg j t ht]

theorem residual_mass_test (hb : 0 < β)
    (d : unitProfile Γ hb w₀ =ᵐ[clock2] D) (q : ℝ) :
    (∫ y : ℝ × ℝ, profile Γ hb w₀ |β*y.1-β*y.2| - q ∂clock2) =
      inner ℝ (probeMark hb 0) D - q := by
  have v := (Lp.memLp D).integrable (by norm_num)
  have e : (∫ y : ℝ × ℝ, profile Γ hb w₀ |β*y.1-β*y.2| - q ∂clock2) =
      ∫ y, D y - q ∂clock2 :=
    integral_congr_ae (d.mono (fun _ h => congrArg (· - q) h))
  rw [e,integral_sub v (integrable_const q),real_inner_comm,probe_pair]
  simp [oscProbe,oscillator,thermal_zero]

-- REPORTS
end SK
end
end
#check SK.residual_representative
#print axioms SK.residual_representative
#check SK.residual_exponent
#print axioms SK.residual_exponent
#check SK.physical_small_field_sign
#print axioms SK.physical_small_field_sign
#check SK.residual_mass_test
#print axioms SK.residual_mass_test
