module

public import UnfrozenPhysicalTrial

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenLower
open UnfrozenTwoFlip

theorem dens_meas (p L G : ℝ) : Measurable (dens p L G) :=
  (weight_meas p L).div_const _

theorem dens_bounds {p L G : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (w : Loop) :
    0 ≤ dens p L G w ∧ dens p L G w ≤ 1 := by
  have hn : 1 ≤ normFactor p L G := by
    unfold normFactor
    linarith [(activeMass_bounds (L:=L) hp G).1]
  exact ⟨div_nonneg (weight_bounds hp.le hL w).1 (normFactor_pos hp).le,
    (div_le_one (normFactor_pos hp)).2 ((weight_bounds hp.le hL w).2.trans hn)⟩

theorem entropy_pointwise {p L G : ℝ} (hp : 0 < p) (w : Loop) :
    dens p L G w * Real.log (dens p L G w) =
    -(p*L)*(dens p L G w * h L w) -
    Real.log (normFactor p L G) * dens p L G w := by
  by_cases hw : w.2.1 ≤ 1
  · have hd : dens p L G w = Real.exp (-(p*L)*h L w) / normFactor p L G := by simp [dens,weight,hw]
    conv_lhs => rw [show Real.log (dens p L G w) = -(p*L)*h L w - Real.log (normFactor p L G) by
      rw [hd,Real.log_div (Real.exp_pos _).ne' (normFactor_pos hp).ne',Real.log_exp]]
    ring
  · have hd : dens p L G w = 0 := by simp [dens,weight,hw]
    simp [hd]

theorem integrable_dens {p L G : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    Integrable (dens p L G) (bare L G) := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL hG]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound (dens_meas p L G).aestronglyMeasurable 1 (.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (dens_bounds hp hL w).1]; exact (dens_bounds hp hL w).2)

theorem integrable_dens_h {p L G : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    Integrable (fun w => dens p L G w * h L w) (bare L G) := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL hG]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound ((dens_meas p L G).mul (h_meas L)).aestronglyMeasurable L
  apply Eventually.of_forall
  intro w
  change ‖dens p L G w * h L w‖ ≤ L
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (dens_bounds hp hL w).1 (h_bounds hL w).1)]
  exact (mul_le_of_le_one_left (h_bounds hL w).1 (dens_bounds hp hL w).2).trans (h_bounds hL w).2

theorem integrable_entropy {p L G : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    Integrable (fun w => dens p L G w * Real.log (dens p L G w)) (bare L G) := by
  simp_rw [entropy_pointwise hp]
  exact ((integrable_dens_h hp hL hG).const_mul _).sub ((integrable_dens hp hL hG).const_mul _)

/-- The reference is the whole, unnormalized bare measure; the zero-density sector costs nothing. -/
theorem entropy_exact {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    -(∫ w, dens p L G w * Real.log (dens p L G w) ∂bare L G) -
      p*L * (∫ w, dens p L G w * h L w ∂bare L G) =
      Real.log (normFactor p L G) := by
  simp_rw [entropy_pointwise hp]
  rw [integral_sub ((integrable_dens_h hp hL.le hG).const_mul _)
    ((integrable_dens hp hL.le hG).const_mul _), integral_const_mul, integral_const_mul,
    dens_integral hp hL hG]
  ring

#print axioms normalizer
#print axioms dens_integral
#print axioms activity_integral
#print axioms integrable_entropy
#print axioms entropy_exact
end Paper3.UnfrozenLower
