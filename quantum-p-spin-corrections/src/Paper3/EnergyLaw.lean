module

public import Paper3.EntropyCost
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
def corr (ν : Measure Loop) (z : Time) := ∫ x, pair x z ∂ν
def energyP (p : ℕ) (β : ℝ) (ν : Measure Loop) := (∫ z, corr ν z ^ p ∂area β)/4
def weight (p : ℕ) (β : ℝ) (w : Paths n) := Real.exp (actionCov p β w w / 2)
def integralZ (μ : Measure Loop) (p : ℕ) (β : ℝ) (E : Set (Paths n)) :=
  ∫ w in E, weight p β w ∂law μ n

theorem pair_site (z : Time) : B (fun x => pair x z) :=
  B.of_bound (pair_meas.comp (f := fun w : Paper3.Loop => (w, z)) (measurable_id.prodMk measurable_const)) fun x => (pair_abs x z).le

theorem corr_unit (ν : Measure Loop) [IsProbabilityMeasure ν] : UnitProfile (corr ν) := by
  refine ⟨pair_meas.stronglyMeasurable.integral_prod_left'.measurable,?_⟩
  intro z
  have hh := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun w => pair w z)
    (C:=1) (ae_of_all _ fun w => by rw [Real.norm_eq_abs,pair_abs])
  simpa [corr,Real.norm_eq_abs] using hh

theorem corr_power (ν : Measure Loop) [IsProbabilityMeasure ν] (p : ℕ) :
    B (fun z => corr ν z ^ p) := by
  apply B.of_bound ((corr_unit ν).1.pow_const p) (c:=1)
  intro z
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ((corr_unit ν).2 z)

theorem energy_abs (p : ℕ) (β : ℝ) (ν : Measure Loop) [IsProbabilityMeasure ν] :
    |energyP p β ν| ≤ (area β).real Set.univ/4 := by
  rw [energyP,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hh := norm_integral_le_of_norm_le_const (μ:=area β) (f:=fun z => corr ν z ^ p)
    (C:=1) (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_pow]
                                    exact pow_le_one₀ (abs_nonneg _) ((corr_unit ν).2 z))
  simpa only [Real.norm_eq_abs,one_mul] using hh

theorem weight_B (n p : ℕ) (hβ : 0 ≤ β) : B (weight (n:=n) p β) := by
  apply B.es
  refine B.of_bound ((diagonal_meas n p β).div_const 2) (c:=n/4*β^2) fun w => ?_
  rw [abs_of_nonneg (div_nonneg (cov_bounds p hβ w).1 (by norm_num))]
  linarith [(cov_bounds p hβ w).2]

theorem int_nn (μ : Measure Loop) (p : ℕ) (β : ℝ) (E : Set (Paths n)) :
    0 ≤ integralZ μ p β E := integral_nonneg fun _ => (Real.exp_pos _).le

theorem grid_mean (ν : Measure Loop) [IsProbabilityMeasure ν] (k : ℕ) (β : ℝ) :
    (∫ z, (∫ x, err k x z ∂ν) ∂area β) = ∫ x, Thermo.loss β k x ∂ν := by
  have hh := B.int (ν.prod (area β)) (err_joint k)
  exact (integral_prod_symm _ hh).symm.trans (integral_prod _ hh)

theorem mean_zero (ν : Measure Loop) [IsProbabilityMeasure ν] (β : ℝ) :
    Tendsto (fun k => ∫ x, Thermo.loss β k x ∂ν) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F:=fun k w => Thermo.loss β k w) (f:=fun _ => 0)
    (fun _ => 2*(area β).real Set.univ)
    (fun k => (site_B β (err_joint k)).meas.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun w => by rw [Real.norm_eq_abs];exact loss_bd β k w)
    (ae_of_all _ fun w => Thermo.loss_zero β w)
  simpa using hh
end Paper3.Lap
