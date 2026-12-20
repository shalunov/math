module
public import SKArticleLeftElastic
public import SKIntervalFold
public import SKLagClosure
public import SKReflectedCloneRadius

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset
open scoped ENNReal
namespace SKCold.ArticleLeft

private theorem thermal_integrable {β t : ℝ} (hβ : 0<β) (ht : t∈Icc 0 β) {m : Measure ℝ}
    [IsFiniteMeasure m] (hm : ∀ᵐ x ∂m,0≤x) : Integrable (SK.thermal β t) m := by
  refine (integrable_const (1:ℝ)).mono' (SK.thermal_kernel_cont β t).aestronglyMeasurable ?_
  filter_upwards [hm] with x hx
  have h := SK.thermal_unit hβ ht hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem folded_origin {β : ℝ} (hβ : 0<β) {H : ℝ→ℝ}
    {m : Measure ℝ} (h : SK.FoldedLaw β H m) : H 0=1 := by
  let _ : IsProbabilityMeasure m := h.prob
  rw [h.value 0 ⟨le_rfl,hβ.le⟩,show SK.thermal β 0=(fun _=>1) by
    funext x
    unfold SK.thermal
    rw [neg_zero,zero_mul,Real.exp_zero,sub_zero,div_self (by positivity)]]
  simp

private theorem folded_symmetry {β : ℝ} {H : ℝ→ℝ} {m : Measure ℝ}
    (h : SK.FoldedLaw β H m) {t : ℝ} (ht : t∈Icc 0 β) : H (β-t)=H t := by
  rw [h.value (β-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,h.value t ht]
  apply integral_congr_ae
  exact .of_forall fun x=>by
    unfold SK.thermal
    rw [show β-(β-t)=t by ring,add_comm (Real.exp (-(β-t)*x))]

private theorem folded_at_most_one {β : ℝ} (hβ : 0<β) {H : ℝ→ℝ}
    {m : Measure ℝ} (h : SK.FoldedLaw β H m) {t : ℝ} (ht : t∈Icc 0 β) : H t≤1 := by
  let _ : IsProbabilityMeasure m := h.prob
  rw [h.value t ht]
  have hw := integral_mono_ae (thermal_integrable hβ ht h.support)
    (integrable_const (1:ℝ)) (h.support.mono fun _ hx=>(SK.thermal_unit hβ ht hx).2)
  simpa only [integral_const,probReal_univ,one_smul] using hw

/-- Assemble the unnormalized positive residual from the exact reflected
phase profile. q=1 is handled without assuming a strict cap on the top
and without dividing by zero. -/
theorem original_residual_positive_fold
    {β q : ℝ} (hβ : 0<β) {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β))
    {m : Measure ℝ} (hH : SK.FoldedLaw β H m)
    (hR : SK.HankelPositive β (fun t=>H t-q)) :
    ∃ r : Measure ℝ, (∀ᵐ x ∂r,0≤x) ∧ r univ=ENNReal.ofReal (1-q) ∧
      ∀ t∈Icc 0 β,H t-q=∫ x,SK.thermal β t x ∂r := by
  have h0 := folded_origin hβ hH
  have hq₁ : q≤1 := by
    have hn := hR.pointwise_on_circle (show (0:ℝ)∈Icc 0 β from ⟨le_rfl,hβ.le⟩)
    change 0≤H 0-q at hn
    linarith only [hn,h0]
  rcases hq₁.eq_or_lt with rq|hq
  · have hel (t : ℝ) (ht : t∈Icc 0 β) : H t=1 :=
      le_antisymm (folded_at_most_one hβ hH ht) (by
        have hn := hR.pointwise_on_circle ht
        change 0≤H t-q at hn
        linarith only [hn,rq])
    refine ⟨0,by simp,by simp [rq],fun t ht=>?_⟩
    simp [hel t ht,rq]
  · let F := fun t : ℝ=>(H t-q)/(1-q)
    have hd : 0<1-q := sub_pos.mpr hq
    have hFold : ∃! r,SK.FoldedLaw β F r := SK.microscopic_folding hβ
      ((hC.sub continuousOn_const).div_const (1-q)) (by simp [F,h0,hd.ne'])
      (fun t ht=>by simp only [F,folded_symmetry hH ht])
      (by
        intro k u a hu
        have h := hR k u a hu
        change 0≤SK.hankel F u a
        have hs : SK.hankel F u a=SK.hankel (fun t=>H t-q) u a/(1-q) := by
          simp only [SK.hankel,F,Finset.sum_div,mul_div_assoc]
        rw [hs]
        exact div_nonneg h hd.le)
    obtain ⟨r,hr,_⟩ := hFold
    let _ : IsProbabilityMeasure r := hr.prob
    refine ⟨ENNReal.ofReal (1-q) • r,Measure.ae_smul_measure hr.support _,?_,fun t ht=>?_⟩
    · simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    · rw [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul,← hr.value t ht]
      change H t-q=(1-q)*((H t-q)/(1-q))
      field_simp

/-- Literal Article (sk-marked-folded) on the same existing phase
frequency law. Positivity of the difference measure is a conclusion of
the reflected Hankel witness, not a zero-atom premise. -/
theorem original_same_phase_folded_split
    {β q : ℝ} (hβ : 0<β) {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β))
    {law : ProbabilityMeasure ℝ} (hH : SK.FoldedLaw β H (law : Measure ℝ)) (hq : 0≤q)
    (hR : SK.HankelPositive β (fun t=>H t-q)) :
    ∃ f : FoldedSplit q law, (∀ᵐ x ∂f.residual,0≤x) ∧
      f.residual univ=ENNReal.ofReal (1-q) ∧
      ∀ t∈Icc 0 β,H t-q=∫ x,SK.thermal β t x ∂f.residual := by
  obtain ⟨r,hr,hMass,hLag⟩ := original_residual_positive_fold hβ hC hH hR
  have hs : 0≤1-q := by
    have hn := hR.pointwise_on_circle (show (0:ℝ)∈Icc 0 β from ⟨le_rfl,hβ.le⟩)
    change 0≤H 0-q at hn
    simpa only [folded_origin hβ hH] using hn
  let _ : IsFiniteMeasure r := ⟨hMass ▸ ENNReal.ofReal_lt_top⟩
  let a := ENNReal.ofReal q • Measure.dirac (0:ℝ)
  have ha : ∀ᵐ x ∂a,0≤x := Measure.ae_smul_measure (by simp [ae_dirac_eq]) _
  have hm : SK.FoldedLaw β H (r+a) := by
    refine ⟨⟨?_⟩,ae_add_measure_iff.mpr ⟨hr,ha⟩,fun t ht=>?_⟩
    · rw [Measure.add_apply,hMass]
      change ENNReal.ofReal (1-q)+(ENNReal.ofReal q • Measure.dirac (0:ℝ)) univ=1
      simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_add hs hq]
      simp
    · have iR := thermal_integrable hβ ht hr
      have iA : Integrable (SK.thermal β t) a :=
        (integrable_dirac (a:=0) (f:=SK.thermal β t) (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure iR iA,← hLag t ht]
      have hA : (∫ x,SK.thermal β t x ∂a)=q := by
        dsimp [a]
        rw [integral_smul_measure,ENNReal.toReal_ofReal hq,smul_eq_mul,
          integral_dirac,SK.thermal_zero,mul_one]
      rw [hA,sub_add_cancel]
  exact ⟨⟨r,SK.folding_unique hβ hH hm⟩,hr,hMass,hLag⟩

/-- Consume the checked same-retained-profile reflected radius: the
outside physical comparison q≤s occurs only here and is not asserted
for an arbitrary mark or for the unselected ensemble. -/
theorem original_same_phase_folded_split_of_radius
    {β q s : ℝ} (hβ : 0<β) {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β))
    {law : ProbabilityMeasure ℝ} (hH : SK.FoldedLaw β H (law : Measure ℝ)) (hq : 0≤q)
    (hqs : q≤s) (hR : SK.HankelPositive β (fun t=>H t-s)) :
    ∃ f : FoldedSplit q law, (∀ᵐ x ∂f.residual,0≤x) ∧
      f.residual univ=ENNReal.ofReal (1-q) ∧
      ∀ t∈Icc 0 β,H t-q=∫ x,SK.thermal β t x ∂f.residual :=
  original_same_phase_folded_split hβ hC hH hq (hR.lower_static hqs)

end SKCold.ArticleLeft
end

#print axioms SKCold.ArticleLeft.original_residual_positive_fold
#print axioms SKCold.ArticleLeft.original_same_phase_folded_split
#print axioms SKCold.ArticleLeft.original_same_phase_folded_split_of_radius
