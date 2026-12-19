module

public import PhysicalWeightRotate
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Paper3.PhysicalGlue
open Paper3.Cut
variable {n : ℕ}

def rotateTogether (T r : ℝ) (ω : Paths n) : Paths n :=
  fun i => rotateLoop T r (ω i)

theorem rotateLoop_joint_meas (T : ℝ) : Measurable (fun z : Loop × ℝ => rotateLoop T z.2 z.1) := by
  apply Measurable.prodMk measurable_value
  apply Measurable.prodMk (measurable_snd.fst.comp measurable_fst)
  apply measurable_pi_iff.mpr
  intro j
  let s (z : Loop × ℝ) := z.1.2.2 j
  have hs : Measurable s := (measurable_pi_apply j).comp (measurable_snd.snd.comp measurable_fst)
  have hc : Measurable (fun z : Loop × ℝ => onCircle T z.2 (s z)) := by
    unfold onCircle
    exact Measurable.ite (measurableSet_lt measurable_snd hs)
      (hs.sub measurable_snd) ((hs.add_const _).sub measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_const
    (measurable_const.mul (measurable_snd.fst.comp measurable_fst))) hc measurable_const

theorem rotateTogether_joint_meas (n : ℕ) (T : ℝ) :
    Measurable (fun z : Paths n × ℝ => rotateTogether T z.2 z.1) :=
  by
    apply measurable_pi_iff.mpr
    intro i
    unfold rotateTogether
    exact (rotateLoop_joint_meas T).comp
      (f:=fun z : Paths n × ℝ => (z.1 i,z.2))
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

/-- The exact factor-two averaging at fixed disorder for actual original weighted bareN.
    The half-good hypothesis is the common-cut geometry estimate, not an independence assumption. -/
theorem physical_common_rotation_half {n : ℕ} (V : Spin n → ℝ) {T Γ : ℝ}
    (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, r ∈ Set.Icc 0 T) {G B : Set (Paths n)}
    (hG : MeasurableSet G) (hB : MeasurableSet B)
    (hcut : ∀ ω ∈ G, 1 ≤ 2*ν {r | rotateTogether T r ω ∈ B}) :
    (∫⁻ ω in G, ENNReal.ofReal (Real.exp (actionV T V ω)) ∂bareN n T Γ) ≤
      2*(∫⁻ ω in B, ENNReal.ofReal (Real.exp (actionV T V ω)) ∂bareN n T Γ) := by
  let μ := bareN n T Γ
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [bareN_mass n hT hΓ]; exact ENNReal.ofReal_lt_top⟩
  let w (ω : Paths n) := ENNReal.ofReal (Real.exp (actionV T V ω))
  let F (ω : Paths n) := B.indicator (fun _ => (1:ℝ≥0∞)) ω
  let H (z : Paths n × ℝ) := w z.1 * F (rotateTogether T z.2 z.1)
  have hw : Measurable w := (measurable_actionV V T).exp.ennreal_ofReal
  have hF : Measurable F := measurable_const.indicator hB
  have hH : Measurable H := (hw.comp measurable_fst).mul (hF.comp (rotateTogether_joint_meas n T))
  have he (ω : Paths n) : (∫⁻ r, H (ω,r) ∂ν) = w ω * ν {r | rotateTogether T r ω ∈ B} := by
    have hr : Measurable (fun r : ℝ => rotateTogether T r ω) :=
      (rotateTogether_joint_meas n T).comp (f := fun r : ℝ => (ω, r))
        (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun r => F (rotateTogether T r ω)) :=
      hF.comp hr
    have hs : MeasurableSet {r | rotateTogether T r ω ∈ B} :=
      hB.preimage hr
    change (∫⁻ r, w ω * F (rotateTogether T r ω) ∂ν) = _
    rw [lintegral_const_mul _ hm]
    change w ω * (∫⁻ r, {r | rotateTogether T r ω ∈ B}.indicator (fun _ => 1) r ∂ν) = _
    rw [lintegral_indicator_const hs,one_mul]
  have hp (ω : Paths n) : G.indicator w ω ≤ 2*(∫⁻ r, H (ω,r) ∂ν) := by
    by_cases h : ω ∈ G
    · rw [Set.indicator_of_mem h,he]
      calc
        w ω = w ω * 1 := by simp
        _ ≤ w ω*(2*ν {r | rotateTogether T r ω ∈ B}) := by
          simpa only [mul_comm] using mul_le_mul_left (hcut ω h) (w ω)
        _ = _ := by ac_rfl
    · simp [h]
  have hright : (∫⁻ ω, ∫⁻ r, H (ω,r) ∂ν ∂μ) = ∫⁻ ω in B, w ω ∂μ := by
    rw [← lintegral_prod H hH.aemeasurable,lintegral_prod_symm' H hH]
    have hh : (fun r => ∫⁻ ω, H (ω,r) ∂μ) =ᵐ[ν] fun _ => ∫⁻ ω in B, w ω ∂μ := by
      filter_upwards [hν] with r hr
      change (∫⁻ ω, w ω*F (fun i => rotateLoop T r (ω i)) ∂μ) = _
      rw [rotate_weighted_bareN V hr.1 hr.2 hΓ F hF]
      rw [← lintegral_indicator hB]
      apply lintegral_congr
      intro ω
      by_cases hb : ω ∈ B <;> simp [F,hb,w]
    rw [lintegral_congr_ae hh,lintegral_const,measure_univ, mul_one]
  rw [← lintegral_indicator hG,← hright,← lintegral_const_mul _ hH.lintegral_prod_right']
  exact lintegral_mono hp

#print axioms rotateTogether_joint_meas
#print axioms physical_common_rotation_half
end Paper3.PhysicalGlue

