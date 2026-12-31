import Lipecki2015.Regular
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

variable {μ : Measure X} [μ.Regular]

/-- On a compact base, regularity gives continuous scalar approximants in L¹. -/
theorem base_approx {b : X → ℝ} (hb : Integrable b μ) {ε : ℝ} (ep : 0 < ε) :
    ∃ g : C(X,ℝ), (∫ x, ‖b x - g x‖ ∂μ) < ε := by
  have dense : ∀ (c : ℝ) ⦃A : Set X⦄, MeasurableSet A → μ A < ∞ →
      ∀ {t : ℝ≥0∞}, t ≠ 0 → ∃ g : X → ℝ,
        eLpNorm (g - A.indicator (fun _ => c)) 1 μ ≤ t ∧ Continuous g := by
    intro c A a fin t t0
    obtain ⟨δ,d,z⟩ := ENNReal.exists_pos_mul_lt (enorm_ne_top : ‖c‖ₑ ≠ ∞) t0
    have d2 := (ENNReal.half_pos d.ne').ne'
    obtain ⟨K,ka,hk,sk⟩ := a.exists_isCompact_sdiff_lt fin.ne d2
    obtain ⟨U,au,hu,_,su⟩ := a.exists_isOpen_sdiff_lt fin.ne d2
    obtain ⟨g,gk,_,gu,gi⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk hu (ka.trans au)
    have small : μ (U \ K) ≤ δ := by
      have sub : U \ K ⊆ (U \ A) ∪ (A \ K) := fun x hx =>
        or_iff_not_imp_left.mpr fun h => ⟨by_contra fun h' => h ⟨hx.1,h'⟩,hx.2⟩
      exact (measure_mono sub).trans ((measure_union_le _ _).trans
        ((add_le_add su.le sk.le).trans_eq (ENNReal.add_halves _)))
    refine ⟨fun x => g x * c,?_,g.continuous.mul continuous_const⟩
    have ms := hu.measurableSet.diff hk.isClosed.measurableSet
    refine (eLpNorm_mono ((g.continuous.mul continuous_const).aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator a)) (g := (U \ K).indicator (fun _ => c)) ?_).trans ?_
    · intro x
      simp only [Pi.sub_apply, Pi.mul_apply]
      by_cases k : x ∈ K
      · rw [indicator_of_mem (ka k),show g x = 1 from gk k,one_mul,sub_self,norm_zero]
        exact norm_nonneg _
      by_cases u : x ∈ U
      · rw [indicator_of_mem (show x ∈ U \ K from ⟨u,k⟩)]
        by_cases ax : x ∈ A
        · rw [indicator_of_mem ax,← sub_one_mul, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (by
            rw [Real.norm_eq_abs,abs_le]
            constructor <;> linarith [(gi x).1,(gi x).2])
        · rw [indicator_of_notMem ax,sub_zero,norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (by
            rw [Real.norm_eq_abs,abs_of_nonneg (gi x).1]; exact (gi x).2)
      · rw [indicator_of_notMem (show x ∉ A from fun h => u (au h)),
          image_eq_zero_of_notMem_tsupport (fun h => u (gu h)),zero_mul,sub_zero,norm_zero]
        exact norm_nonneg _
    · rw [eLpNorm_indicator_const ms.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
      simpa [mul_comm] using (mul_le_mul_of_nonneg_right small (bot_le : (0 : ℝ≥0∞) ≤ ‖c‖ₑ)).trans z.le
  obtain ⟨g,hg,cg⟩ := (memLp_one_iff_integrable.mpr hb).induction_dense ENNReal.one_ne_top
    Continuous dense (fun _ _ h k => h.add k) (ENNReal.half_pos (ENNReal.ofReal_pos.mpr ep).ne').ne'
  have hm := hb.aestronglyMeasurable.sub cg.aestronglyMeasurable
  refine ⟨⟨g,cg⟩,?_⟩
  change (∫ x, ‖(b - g) x‖ ∂μ) < ε
  rw [integral_norm_eq_lintegral_enorm hm,← eLpNorm_one_eq_lintegral_enorm hm]
  exact ENNReal.toReal_lt_of_lt_ofReal
    (hg.trans_lt (ENNReal.half_lt_self (ENNReal.ofReal_pos.mpr ep).ne' ENNReal.ofReal_ne_top))
end Lipecki2015
