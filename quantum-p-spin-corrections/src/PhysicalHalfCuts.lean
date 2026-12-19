module

public import PhysicalShorterCrop
public import CutGeometry3
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut
variable {n : ℕ}

def rotationProb (T : ℝ) : Measure ℝ := (ENNReal.ofReal T)⁻¹ • Latest.timeLaw T

theorem rotationProb_probability {T : ℝ} (hT : 0<T) : IsProbabilityMeasure (rotationProb T) := by
  refine ⟨?_⟩
  unfold rotationProb Latest.timeLaw
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,sub_zero,
    smul_eq_mul,ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr hT).ne'
  · exact ENNReal.ofReal_lt_top.ne

theorem rotationProb_support (T : ℝ) : ∀ᵐ r ∂rotationProb T, r ∈ Set.Icc 0 T := by
  unfold rotationProb Latest.timeLaw
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem rotationProb_preserves {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) :
    MeasurePreserving (onCircle T r) (rotationProb T) (rotationProb T) := by
  refine ⟨circle_clock_meas _ _,?_⟩
  unfold rotationProb
  rw [Measure.map_smul, (circle_clock_preserves hr hrt).map_eq]
  exact (circle_clock_meas _ _).aemeasurable

theorem rotationProb_mean (p : ℕ) {T : ℝ} (hT : 0 ≤ T) (ω : Paths n) :
    (∫ t, FrozenUpper.physical_feature p (state ω t) ∂rotationProb T) = bareFeatureMean p T ω := by
  unfold rotationProb Latest.timeLaw bareFeatureMean
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hT]

def sampleCut (T δ : ℝ) (j : ℕ) (r : ℝ) : ℝ := onCircle T (T-(j:ℝ)*δ) r

/-- Markov and the union bound for the actual original feature at all commonly rotated cuts.
    The clock can be wrapped in one common variable; no independent resampling is used. -/
theorem physical_good_cut_probability (hn : 0<n) (p M : ℕ) (hM : 0<M) {δ : ℝ} (hδ : 0<δ)
    (ω : Paths n) {e : ℝ} (he0 : 0<e)
    (hdef : 1-‖bareFeatureMean p ((M:ℝ)*δ) ω‖^2 ≤ e) :
    1-(M:ℝ)*Real.sqrt e ≤
      (rotationProb ((M:ℝ)*δ)).real {r | ∀ j : Fin M,
        ‖FrozenUpper.physical_feature p (state ω (sampleCut ((M:ℝ)*δ) δ j.val r)) -
          bareFeatureMean p ((M:ℝ)*δ) ω‖ ≤ Real.sqrt (Real.sqrt e)} := by
  let T := (M:ℝ)*δ
  have hT : 0<T := mul_pos (by exact_mod_cast hM) hδ
  let μ := rotationProb T
  haveI : IsProbabilityMeasure μ := rotationProb_probability hT
  let v (t : ℝ) := FrozenUpper.physical_feature p (state ω t)
  let z := bareFeatureMean p T ω
  have hv : Measurable v := (measurable_of_countable (FrozenUpper.physical_feature (n:=n) p)).comp
    (measurable_state.comp (f := fun t : ℝ => (ω, t)) (measurable_const.prodMk measurable_id))
  have hu (t : ℝ) : ‖v t‖=1 := FrozenUpper.feature_unit hn p _
  have hi : Integrable v μ := Integrable.of_bound hv.aestronglyMeasurable 1
    (ae_of_all _ fun t => (hu t).le)
  have hz : (∫ t, v t ∂μ) = z := rotationProb_mean p hT.le ω
  let F (t : ℝ) := ‖v t-z‖^2
  have hFm : Measurable F := ((hv.sub_const _).norm).pow_const 2
  have hFi : Integrable F μ := by
    apply Integrable.of_bound hFm.aestronglyMeasurable ((1+‖z‖)^2)
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa [hu t] using norm_sub_le (v t) z
  have hsmall : (∫ t, F t ∂μ) ≤ e := by
    have hh := FrozenUpper.unit_variance hi (ae_of_all _ hu)
    rw [hz] at hh
    exact hh.trans_le hdef
  have hs (j : Fin M) : MeasurePreserving (sampleCut T δ j.val) μ μ := by
    have hj : (j.val:ℝ) ≤ M := by exact_mod_cast j.isLt.le
    apply rotationProb_preserves
    · dsimp [T]
      nlinarith [mul_le_mul_of_nonneg_right hj hδ.le]
    · dsimp [T]
      nlinarith [mul_nonneg (Nat.cast_nonneg j.val) hδ.le]
  let r := Real.sqrt (Real.sqrt e)
  have hr : 0<r := by dsimp [r]; positivity
  have hrdiv : e/r^2 = Real.sqrt e := by
    rw [show r^2=Real.sqrt e from Real.sq_sqrt (Real.sqrt_nonneg _),
      div_eq_iff (Real.sqrt_pos.2 he0).ne']
    nlinarith [Real.sq_sqrt he0.le]
  have hlarge := FrozenUpper.simultaneous_cuts (μ:=μ) (e:=e)
    (fun j t => ‖v (sampleCut T δ j.val t)-z‖)
    (fun j => ((hv.comp (hs j).measurable).sub_const _).norm) (fun _ _ => norm_nonneg _)
    (fun j => by
      have hmap : Integrable F (Measure.map (sampleCut T δ j.val) μ) := by
        rwa [(hs j).map_eq]
      exact hmap.comp_measurable (hs j).measurable)
    hr (fun j => by
      have hmap := integral_map (μ:=μ) (hs j).measurable.aemeasurable hFm.aestronglyMeasurable
      rw [(hs j).map_eq] at hmap
      exact hmap.symm.trans_le hsmall)
  simpa only [hrdiv] using hlarge

#print axioms physical_good_cut_probability
end Paper3.OpenGlue

