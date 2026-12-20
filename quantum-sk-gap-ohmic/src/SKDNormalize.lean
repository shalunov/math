module
public import SKDMoments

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

def weightedDraw (μ : Measure P) (W : P → ℝ) :=
  ENNReal.ofReal (∫ z, W z ∂μ)⁻¹ • μ.withDensity (fun z => ENNReal.ofReal (W z))

def usableWeight (μ : Measure P) (W : P → ℝ) :=
  Measurable W ∧ Integrable W μ ∧ ∀ᵐ z ∂μ, 1 ≤ W z

theorem weight_mass (u : usableWeight μ f) : 1 ≤ ∫ z, f z ∂μ := by
  simpa using integral_mono_ae (integrable_const 1) u.2.1 u.2.2

theorem weight_integral (u : usableWeight μ f) (g : P → ℝ) :
    (∫ z, g z ∂weightedDraw μ f) = (∫ z, f z * g z ∂μ) / ∫ z, f z ∂μ := by
  have a := zero_lt_one.trans_le (weight_mass u)
  rw [weightedDraw,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul u.1.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr a.le),smul_eq_mul,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [u.2.2] with p h
  rw [ENNReal.toReal_ofReal (zero_le_one.trans h),smul_eq_mul]

theorem weight_set (u : usableWeight μ f) {U : Set P} (e : MeasurableSet U) :
    (weightedDraw μ f).real U = (∫ z in U, f z ∂μ) / ∫ z, f z ∂μ := by
  rw [← integral_indicator_one e,weight_integral u,← integral_indicator e]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ U <;> simp [h]

theorem weight_normalized (u : usableWeight μ f) : IsProbabilityMeasure (weightedDraw μ f) := by
  have h := weight_set u MeasurableSet.univ
  rw [setIntegral_univ,div_self (zero_lt_one.trans_le (weight_mass u)).ne'] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem weight_denominator (u : usableWeight μ f) (U : Set P) :
    μ.real U ≤ ∫ z in U, f z ∂μ := by
  simpa using integral_mono_ae (integrable_const (1:ℝ)) u.2.1.integrableOn
    (ae_restrict_of_ae (s:=U) u.2.2)

theorem weighted_equiv (u : usableWeight μ f) :
    weightedDraw μ f ≪ μ ∧ μ ≪ weightedDraw μ f := by
  have := weight_normalized u
  constructor
  · intro s e
    simp [weightedDraw,Measure.smul_apply,withDensity_absolutelyContinuous _ _ e]
  apply Measure.AbsolutelyContinuous.mk
  intro U e v
  have a := weight_set u e
  rw [measureReal_def,v,ENNReal.toReal_zero] at a
  have b := (div_eq_zero_iff.mp a.symm).resolve_right (zero_lt_one.trans_le (weight_mass u)).ne'
  have c := (weight_denominator u U).trans_eq b
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm c ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top μ _)

-- REPORTS
end SK
end
end
#check SK.weight_mass
#print axioms SK.weight_mass
#check SK.weight_integral
#print axioms SK.weight_integral
#check SK.weight_set
#print axioms SK.weight_set
#check SK.weight_normalized
#print axioms SK.weight_normalized
#check SK.weight_denominator
#print axioms SK.weight_denominator
#check SK.weighted_equiv
#print axioms SK.weighted_equiv
