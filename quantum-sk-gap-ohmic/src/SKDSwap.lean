module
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

variable {ν₀ : Measure T} [IsFiniteMeasure ν₀] {H : P → T → ℝ} {B : ℝ}

theorem swap_upper (e : Measurable (Function.uncurry H))
    (v : ∀ᵐ x ∂ν₀, (∀ g, 0 ≤ H g x) ∧ Integrable (fun g => H g x) μ ∧
      (∫ g, H g x ∂μ) ≤ B) :
    Integrable (Function.uncurry H) (μ.prod ν₀) ∧
    (∫ g, ∫ x, H g x ∂ν₀ ∂μ) ≤ ν₀.real Set.univ * B := by
  have k : Integrable (Function.uncurry H) (μ.prod ν₀) := by
    apply (integrable_prod_iff' e.aestronglyMeasurable).mpr
    refine ⟨v.mono fun _ h => h.2.1, (integrable_const B).mono'
      e.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [v] with x h
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (h.1 _),
      abs_of_nonneg (integral_nonneg (μ:=μ) (f:=fun g => H g x) h.1)]
    exact h.2.2
  refine ⟨k,?_⟩
  rw [integral_integral_swap k,← smul_eq_mul,← integral_const]
  exact integral_mono_ae k.integral_prod_right (integrable_const _) (v.mono fun _ h => h.2.2)

theorem integrate_upper {H : P → ℝ} (u : 0 ≤ B) (v : ∀ᵐ g ∂μ, H g ≤ B) :
    (∫ g, H g ∂μ) ≤ B := by
  by_cases h : Integrable H μ
  · simpa using integral_mono_ae h (integrable_const B) v
  rwa [integral_undef h]

-- REPORTS
end SK
end
end
#check SK.swap_upper
#print axioms SK.swap_upper
#check SK.integrate_upper
#print axioms SK.integrate_upper
