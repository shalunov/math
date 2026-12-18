module

public import Paper3.CrossProfile
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
def rawPair (n p : ℕ) (β : ℝ) (u : (Paths n × Paths n) × Couplings n p) :=
  Real.exp (action β u.2 u.1.1)*Real.exp (action β u.2 u.1.2)

theorem join_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (h : Measurable f) :
    Measurable (fun z : (X × X) × Y => f (z.1.1,z.2)*f (z.1.2,z.2)) :=
  (h.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (h.comp (measurable_fst.snd.prodMk measurable_snd))

theorem raw_pair_meas (n p : ℕ) (β : ℝ) : Measurable (rawPair n p β) :=
  join_meas (joint_exp n p β)

theorem raw_pair_int (m : Measure (Paths n)) [IsFiniteMeasure m] (p : ℕ) (hβ : 0 ≤ β) :
    Integrable (rawPair n p β) ((m.prod m).prod (disorder n p)) := by
  have hm := raw_pair_meas n p β
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro z
    apply Integrable.of_integral_ne_zero
    unfold rawPair
    rw [joint_expect]
    unfold jointWeight weight
    positivity
  apply Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    (Real.exp (n*β^2))
  apply ae_of_all
  intro z
  simp only [rawPair,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    joint_expect]
  rw [Real.norm_of_nonneg (by unfold jointWeight weight; positivity)]
  exact joint_upper p hβ z

theorem pair_second (m : Measure (Paths n)) [IsFiniteMeasure m] (p : ℕ) (hβ : 0 ≤ β) :
    Integrable (fun g => pathTrace m β g ^ 2) (disorder n p) ∧
    (∫ g, pathTrace m β g ^ 2 ∂disorder n p) = ∫ z, jointWeight p β z ∂m.prod m := by
  have hi := raw_pair_int m p hβ
  have he (g : Couplings n p) :
      (∫ z, rawPair n p β (z,g) ∂m.prod m) = pathTrace m β g ^ 2 := by
    rw [sq]
    exact integral_prod_mul (fun w => Real.exp (action β g w)) (fun w => Real.exp (action β g w))
  have hh := hi.integral_prod_right
  simp only [he] at hh
  refine ⟨hh,?_⟩
  simp_rw [← he]
  refine (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_)
  exact integral_congr_ae (ae_of_all _ fun z => joint_expect p β z)

theorem piece_second (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (E : Set (Paths n)) :
    Integrable (fun g => piece β Γ g E ^ 2) (disorder n p) ∧
    (∫ g, piece β Γ g E ^ 2 ∂disorder n p) =
    ∫ z, weight p β z.1 * weight p β z.2 *
      Real.exp ((n:ℝ)/2 * ∫ t, crossQ z.1 z.2 t ^ p ∂area β)
      ∂((bareN n β Γ).restrict E).prod ((bareN n β Γ).restrict E) := by
  have := bare_fin hβ hΓ
  obtain ⟨hi,he⟩ := pair_second ((law (bare β Γ) n).restrict E) p hβ
  exact ⟨hi,he.trans (integral_congr_ae (ae_of_all _ fun z => by rw [jointWeight,cross_integral]))⟩
end Paper3.Lap
