module

public import Paper3.HullRatio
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
theorem unit_integral {m : Measure Loop} [IsFiniteMeasure m] (hm : 0 < m.real Set.univ)
    (p : ℕ) (β : ℝ) (E : Set (Paths n)) :
    integralZ m p β E = m.real Set.univ ^ n * integralZ (unitLaw m) p β E := by
  rw [integralZ,integralZ,unit_pi hm,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hm.ne')]

def Qset (β Γ r : ℝ) (n : ℕ) := blBall (bare β Γ) code r n
def Qmean (β Γ r : ℝ) (p n : ℕ) :=
  ∫ g, piece β Γ g (Qset β Γ r n) ∂disorder n p

theorem Qpos (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (hr : 0 < r) :
    ∀ᶠ n in atTop, 0 < Qmean β Γ r p n := by
  have := bare_fin hβ hΓ
  have := unit_prob (bare_pos hβ hΓ)
  filter_upwards [region_pos (unitLaw (bare β Γ)) p hβ hr] with n hn
  rw [Qmean,Qset,normalized_moment hβ hΓ]
  exact mul_pos (pow_pos (Real.cosh_pos _) _) hn

theorem bare_ratio (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    price β n * integralZ (bare β Γ) p β (hull (Qset β Γ r n)) ≤
      Real.exp (n*ε) * Qmean β Γ r p n := by
  have := bare_fin hβ hΓ
  have hm := bare_pos hβ hΓ
  have := unit_prob hm
  filter_upwards [hull_ratio (unit_symmetric β Γ) p hβ hr he] with n hn
  rw [Qmean,Qset,bare_moment hβ hΓ,unit_integral hm,unit_integral hm,
    mul_left_comm,mul_left_comm (Real.exp _)]
  rw [region,unit_ball hm] at hn
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem Qsecond (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hp : 2 ≤ p) (hr : 0 < r)
    (hc : ∀ n : ℕ, 0 < n → Small p β (Qset β Γ r n)) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ g, piece β Γ g (Qset β Γ r n) ^ 2 ∂disorder n p) /
      (Qmean β Γ r p n)^2 ≤ Real.exp (n*ε) := by
  have := bare_fin hβ hΓ
  filter_upwards [bare_ratio hβ hΓ p hr he,Qpos hβ hΓ p hr,eventually_gt_atTop 0]
    with n hn hm hn'
  rw [div_le_iff₀ (by positivity)]
  refine (pair_bound (m:=bare β Γ) (flip_preserving β Γ) hp hn' hβ
    (bl_meas (bare β Γ) code_meas r n) (hc n hn')).trans ?_
  have ha : integralZ (bare β Γ) p β (Qset β Γ r n) = Qmean β Γ r p n :=
    (bare_moment hβ hΓ p _).symm
  unfold Qset at ha
  rw [ha,sq,← mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hn hm.le

theorem small_eventual (hβ : 0 < β) (hΓ : 0 < Γ) {b : ℕ → ℝ} (hb : Shrinks b) :
    ∀ᶠ p in atTop, ∀ n : ℕ, 0 < n → Small p β (Qset β Γ (b p) n) := by
  filter_upwards [uniform_cross hβ hΓ hb zero_lt_one] with p hp
  exact fun n hn w hw v hv => (hp n hn w hw v hv).le
end Paper3.Lap
