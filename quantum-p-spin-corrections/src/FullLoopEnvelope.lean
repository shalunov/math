module

public import IsolationArcs

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Paper3.UnfrozenUpper

theorem physical_support_ae (L Γ : ℝ) :
    ∀ᵐ ω ∂Paper3.bare L Γ, ω ∈ kept (Icc 0 L) := by
  unfold Paper3.bare
  apply Measure.ae_sum_iff.mpr
  intro k
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  have h (b : Bool) : ∀ᵐ ω ∂(Paper3.cube L k).map (Paper3.encode k b), ω ∈ kept (Icc 0 L) := by
    apply (ae_map_iff (Paper3.encode_meas k b).aemeasurable (kept_meas measurableSet_Icc)).mpr
    have hu (j : Fin (2*k)) : ∀ᵐ u ∂Paper3.cube L k, u j ∈ Icc (0:ℝ) L :=
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (2*k) => volume.restrict (Icc (0:ℝ) L))
        (i:=j)).eventually (ae_restrict_mem measurableSet_Icc)
    have hU := ae_all_iff.mpr hu
    filter_upwards [hU] with u hu
    intro j hj
    change j<2*k at hj
    simpa [Paper3.encode,hj] using hu ⟨j,hj⟩
  exact ⟨h false,h true⟩

/-- Full upper envelope for the original quadratic shape moment.
    The non-near deleted paths pay an exponential penalty from the
    exact neighboring signs on the retained portions of both arcs. -/
theorem full_loop_quadratic_envelope {L Γ gamma delta eta : ℝ}
    (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (hgamma : 0 ≤ gamma) (hd : 0 ≤ delta) (hd' : delta ≤ 1)
    (he : 0 < eta) (heL : eta < L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B ⊆ Icc 0 L) :
    let C := Icc (0:ℝ) L \ B
    let ell := volume.real C
    let w := volume.real B
    let k := gamma*(1-delta)*ell
    (∫ ω, Real.exp (-gamma*occFold C ω*(ell-occFold C ω)) ∂Paper3.bare L Γ) ≤
      Paper3.Cut.partition ell Γ (tilt k false) +
      Paper3.Cut.partition ell Γ (tilt k true) +
      Real.cosh (L*Γ)*Real.exp (-gamma*delta*ell^2/2) +
      Γ^2*w*(6*eta)*Real.cosh (L*Γ) +
      Γ*w*Real.sinh (L*Γ)*Real.exp (-gamma*(eta-w)*ell/2) := by
  let μ := Paper3.bare L Γ
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  let w := volume.real B
  let k := gamma*(1-delta)*ell
  let z := Real.exp (-gamma*(eta-w)*ell/2)
  let F : Paper3.Loop → ℝ := fun ω => Real.exp (-gamma*occFold C ω*(ell-occFold C ω))
  let S := kept C
  let E := closeMarked L eta B
  let M := hasMark B
  let U : Paper3.Loop → ℝ := S.indicator F
  let V : Paper3.Loop → ℝ := E.indicator (fun _=>1)
  let W : Paper3.Loop → ℝ := M.indicator (fun _=>z)
  have hC : MeasurableSet C := measurableSet_Icc.diff hB
  have hCI : C ⊆ Icc 0 L := sdiff_subset
  have hS : MeasurableSet S := kept_meas hC
  have hE : MeasurableSet E := closeMarked_meas hB
  have hM : MeasurableSet M := hasMark_meas hB
  haveI : IsFiniteMeasure μ :=
    ⟨by dsimp [μ]; rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hF0 (ω : Paper3.Loop) : F ω ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hx := occFold_bounds hCI ω
    have hell : 0 ≤ ell := measureReal_nonneg
    have hdiff : 0 ≤ ell-occFold C ω := by linarith [hx.2]
    nlinarith [mul_nonneg (mul_nonneg hgamma hx.1) hdiff]
  have hF : Integrable F μ := by
    have hFold : Measurable (occFold C) := (occ_meas _ _).min (occ_meas _ _)
    apply Integrable.of_bound (C:=1)
    · exact ((measurable_const.mul hFold).mul (measurable_const.sub hFold)).exp.aestronglyMeasurable
    · exact Eventually.of_forall (fun ω => by simpa [F,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hF0 ω)
  have hU : Integrable U μ := hF.indicator hS
  have hV : Integrable V μ := (integrable_const (1:ℝ)).indicator hE
  have hW : Integrable W μ := (integrable_const z).indicator hM
  have hW0 (ω : Paper3.Loop) : 0≤W ω := by
    dsimp [W]; by_cases h : ω∈M <;> simp [Set.indicator,h,z,Real.exp_nonneg]
  have hU0 (ω : Paper3.Loop) : 0≤U ω := by
    dsimp [U]; by_cases h : ω∈S <;> simp [Set.indicator,h,F,Real.exp_nonneg]
  have hV0 (ω : Paper3.Loop) : 0≤V ω := by
    dsimp [V]; by_cases h : ω∈E <;> simp [Set.indicator,h]
  have hpt : ∀ᵐ ω ∂μ, F ω ≤ (U+V+W) ω := by
    filter_upwards [physical_support_ae L Γ, isolated_fold_ae (Γ:=Γ) he heL hB hBL]
      with ω hs hx
    by_cases hm : ω ∈ M
    · by_cases hnear : ω ∈ E
      · have hh : V ω=1 := indicator_of_mem hnear _
        have hh0 := hF0 ω
        change F ω ≤ U ω+V ω+W ω
        linarith [hU0 ω,hW0 ω]
      · have hh : W ω=z := indicator_of_mem hm _
        have hx0 := occFold_bounds hCI ω
        have hxw := hx hm hnear
        have hnon : 0≤ell/2 := by positivity
        have hh' : F ω≤z := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul hxw (show ell/2≤ell-occFold C ω by linarith [hx0.2])
              hnon hx0.1
          nlinarith [mul_le_mul_of_nonneg_left hmul hgamma]
        change F ω ≤ U ω+V ω+W ω
        linarith [hU0 ω,hV0 ω]
    · have hkeep : ω ∈ S := by
        intro j hj
        exact ⟨hs j hj,fun h=>hm ⟨j,hj,h⟩⟩
      have hh : U ω=F ω := indicator_of_mem hkeep _
      change F ω ≤ U ω+V ω+W ω
      linarith [hV0 ω,hW0 ω]
  have hI := integral_mono_ae hF ((hU.add hV).add hW) hpt
  rw [integral_add' (hU.add hV) hW,integral_add' hU hV] at hI
  have hVS : (∫ ω, V ω ∂μ) = μ.real E := by
    dsimp [V]; exact integral_indicator_one hE
  have hWS : (∫ ω, W ω ∂μ) = μ.real M * z := by
    dsimp [W]; rw [integral_indicator_const _ hM,smul_eq_mul]
  have hUS : (∫ ω, U ω ∂μ) ≤
      Paper3.Cut.partition ell Γ (tilt k false) +
      Paper3.Cut.partition ell Γ (tilt k true) +
        Real.cosh (L*Γ)*Real.exp (-gamma*delta*ell^2/2) := by
    dsimp only [U,μ,S]
    rw [integral_indicator hS]
    exact noDeletion_quadratic_envelope hL hΓ hgamma hd hd' hC hCI
  have hES : μ.real E ≤ Γ^2*w*(6*eta)*Real.cosh (L*Γ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (closeMarked_bare hL hΓ he.le hB hBL)
    have hn : 0≤Γ^2*w*(6*eta)*Real.cosh (L*Γ) := by dsimp [w]; positivity
    change μ.real E ≤ (ENNReal.ofReal (Γ^2*w*(6*eta)*Real.cosh (L*Γ))).toReal at h
    rwa [ENNReal.toReal_ofReal hn] at h
  have hMS : μ.real M ≤ Γ*w*Real.sinh (L*Γ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hasMark_bare hL hΓ hB hBL)
    have hsn : 0≤Real.sinh (L*Γ) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hn : 0≤Γ*w*Real.sinh (L*Γ) := by dsimp [w]; positivity
    change μ.real M ≤ (ENNReal.ofReal (Γ*w*Real.sinh (L*Γ))).toReal at h
    rwa [ENNReal.toReal_ofReal hn] at h
  rw [hVS,hWS] at hI
  change (∫ ω,F ω ∂μ) ≤ _
  exact hI.trans (add_le_add (add_le_add hUS hES) (mul_le_mul_of_nonneg_right hMS (Real.exp_nonneg _)))

end Paper3.UnfrozenUpper
