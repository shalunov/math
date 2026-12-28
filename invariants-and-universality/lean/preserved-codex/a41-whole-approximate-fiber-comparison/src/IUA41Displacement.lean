import IUA41Root

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

namespace Grid.Weights
variable {G : Grid Z D} (Q : G.Weights)
variable {μ : Measure Z} {R : Z → Z} (h : G.OK μ R)

def diff (n : ℕ) (w : Z × ℕ) := Q.root n (h.lift w) - Q.root n w

theorem mdiff (n : ℕ) : Measurable (Q.diff h n) :=
  ((Q.mroot n).comp h.mlift).sub (Q.mroot n)

theorem cost (n : ℕ) (z : Z) :
    G.total (fun w => ‖Q.diff h n w‖ₑ ^ 2) z ≤ variation (Q.q n (R z)) (Q.q n z) := by
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (G.inject z)
    (fun d => ENNReal.ofReal |Q.q n (R z) d - Q.q n z d|))
  apply ENNReal.tsum_le_tsum
  intro i
  change ‖Q.root n (R z, (h.nx z i).val) - Q.root n (z,i.val)‖ₑ ^ 2 ≤ _
  rw [Q.root_slot n _ (h.nx z i), Q.root_slot n _ i, h.label_nx]
  exact sqrt_estimate ((Q.prob _ _).nonneg _) ((Q.prob _ _).nonneg _)

variable [IsProbabilityMeasure μ]

theorem diff_vec (n : ℕ) :
    ⇑(G.shift μ R (Q.vec μ n) - Q.vec μ n) =ᵐ[G.law μ] Q.diff h n := by
  refine (Lp.coeFn_sub _ _).trans ?_
  exact ((h.shift_ae _).trans ((Q.vec_ae μ n).comp_tendsto
    h.preserve_lift.quasiMeasurePreserving.tendsto_ae)).sub (Q.vec_ae μ n)

/-- Apply dominated convergence to the conditional sums, bounded by
two. We do not dominate the integrands on the infinite incidence space. -/
theorem tendsto_diff
    (agree : ∀ z, Tendsto (fun n => variation (Q.q n (R z)) (Q.q n z)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ w, ‖Q.diff h n w‖ₑ ^ 2 ∂G.law μ) atTop (𝓝 0) := by
  let F (n : ℕ) (w : Z × ℕ) := ‖Q.diff h n w‖ₑ ^ 2
  have mF (n : ℕ) : Measurable (F n) := (Q.mdiff h n).enorm.pow_const (2 : ℕ)
  have le (n : ℕ) : G.total (F n) ≤ᵐ[μ] fun _ => 2 :=
    Eventually.of_forall fun z => (Q.cost h n z).trans (variation_le (Q.prob n _) (Q.prob n _))
  have lim (z : Z) : Tendsto (fun n => G.total (F n) z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (agree z)
      (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun n => Q.cost h n z)
  have H := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (fun _ => 2) (fun n => G.mtotal (mF n)) le (by simp) (Eventually.of_forall lim)
  simp only [lintegral_zero] at H
  exact H.congr' (Eventually.of_forall fun n => (G.integral μ (mF n)).symm)

include h in
/-- Invariance in variation, with each pair allowed its own rate, gives
almost invariant unit vectors. -/
theorem almost
    (agree : ∀ z, Tendsto (fun n => variation (Q.q n (R z)) (Q.q n z)) atTop (𝓝 0)) :
    Tendsto (fun n => G.shift μ R (Q.vec μ n) - Q.vec μ n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
    (Q.tendsto_diff h agree)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at H
  have L := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp H
  rw [ENNReal.toReal_zero] at L
  refine L.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [Lp.norm_def, eLpNorm_congr_ae (Q.diff_vec h n), energy_norm (Q.mdiff h n)]

end Grid.Weights
end IUA41
