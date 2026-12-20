module

public import SKR102ActualMixedClosed
public import SKR102AEOrderedRate
public import SKWholeClockCurrent

@[expose] public section

namespace SK.ActualTerminal

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

/-- The common physical zero-field ring witness. The identification members
are the exact spin Feynman--Kac inputs for an operator-derived terminal
covariance. The stability lemma does not claim such a matching independently. -/
structure PhysicalCutoffRing (Γ β : ℝ) (K : Kern) (bath corr : ℝ → ℝ) : Prop where
  bath_meas : Measurable bath
  bath_periodic : Function.Periodic bath β
  bath_even : Function.Even bath
  bath_nonneg : ∀ t, 0 ≤ bath t
  bath_bound : ∃ A : ℝ, ∀ t, |bath t| ≤ A
  bath_rep : K =ᵐ[clock2] r102CircleDyad β bath
  correl_meas : Measurable corr
  correl_periodic : Function.Periodic corr β
  correl_bound : ∀ t, |corr t| ≤ 1
  feynman_kac : ∀ z : ℝ × ℝ, z.1 ∈ Icc (0:ℝ) 1 → z.2 ∈ Icc (0:ℝ) 1 →
    r102RingCov Γ β (r102OrdinaryMark β K) z = r102CircleDyad β corr z

theorem physical_dyad_integrable {β : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hB : ∃ B : ℝ, ∀ x, |f x| ≤ B) : Integrable (r102CircleDyad β f) clock2 := by
  obtain ⟨B,hB⟩ := hB
  exact Integrable.of_bound (r102_circle_dyad_meas hm).aestronglyMeasurable B
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB _)

theorem physical_dyad_full_mass {β : ℝ} (hb : 0 < β) {f : ℝ → ℝ}
    (hp : Function.Periodic f β) (hi : Integrable (r102CircleDyad β f) clock2) :
    β * (∫ z, r102CircleDyad β f z ∂clock2) = ∫ t in 0..β, f t := by
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  simp_rw [r102_circle_col_mass hb hp]
  simp

/-- Exact χ_left χ_right stability on the full **physical** time circle
for an ordered bare bath approximation, not an exterior deletion.
There is no differentiability or current assumption here: the verified
original ring comparison and the original support are used directly.
The Feynman--Kac field on each witness is explicit. -/
theorem original_ring_bath_cutoff_lipschitz {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β)
    {J L : Kern} {bathHigh bathLow gHigh gLow : ℝ → ℝ}
    (high : PhysicalCutoffRing Γ β J bathHigh gHigh)
    (low : PhysicalCutoffRing Γ β L bathLow gLow)
    (ord : ∀ t, bathLow t ≤ bathHigh t) :
    (∫ t in 0..β, |gHigh t-gLow t|) ≤
      (∫ t in 0..β, gLow t) * (∫ t in 0..β, gHigh t) *
        (∫ t in 0..β, bathHigh t-bathLow t) := by
  classical
  let C := r102CircleDyad β gLow
  let U := r102CircleDyad β gHigh
  let w (t : ℝ) := bathHigh t-bathLow t
  let W := r102CircleDyad β w
  let c := (∫ t in 0..β, gLow t)/β
  let δ := (∫ t in 0..β, w t)/β
  have cw : Tame C := ⟨r102_circle_dyad_meas low.correl_meas,1,fun z => low.correl_bound _⟩
  have uw : Tame U := ⟨r102_circle_dyad_meas high.correl_meas,1,fun z => high.correl_bound _⟩
  have wm : Measurable w := high.bath_meas.sub low.bath_meas
  have wp : Function.Periodic w β := by
    intro t
    change bathHigh (t+β)-bathLow (t+β)=bathHigh t-bathLow t
    rw [high.bath_periodic,low.bath_periodic]
  have wi : Integrable W clock2 := by
    have iH := physical_dyad_integrable (β := β) high.bath_meas high.bath_bound
    have iL := physical_dyad_integrable (β := β) low.bath_meas low.bath_bound
    exact iH.sub iL
  have ci : Integrable C clock2 := physical_dyad_integrable low.correl_meas ⟨1,low.correl_bound⟩
  have ui : Integrable U clock2 := physical_dyad_integrable high.correl_meas ⟨1,high.correl_bound⟩
  have hc (z : ℝ) : (∫ x,C (x,z) ∂clock) = c :=
    (eq_div_iff hb.ne').mpr (by rw [mul_comm]; exact r102_circle_col_mass hb low.correl_periodic z)
  have hδ (z : ℝ) : (∫ x,W (x,z) ∂clock) = δ :=
    (eq_div_iff hb.ne').mpr (by rw [mul_comm]; exact r102_circle_col_mass hb wp z)
  have hJ : ∀ᵐ z ∂clock2, 0≤J z := high.bath_rep.mono fun z hz => hz.symm ▸ high.bath_nonneg _
  have hL : ∀ᵐ z ∂clock2, 0≤L z := low.bath_rep.mono fun z hz => hz.symm ▸ low.bath_nonneg _
  have hLJ : ∀ᵐ z ∂clock2, L z≤J z := by
    filter_upwards [low.bath_rep,high.bath_rep] with z hl hj
    rw [hl,hj]
    exact ord _
  have hMarkL : ∀ᵐ z ∂clock2, 0≤r102OrdinaryMark β L z :=
    r102_ordinary_mark_nonnegative β hL
  have hMarkLJ : ∀ᵐ z ∂clock2, r102OrdinaryMark β L z≤r102OrdinaryMark β J z := by
    filter_upwards [hLJ,Lp.coeFn_smul (β^2/2) L,Lp.coeFn_smul (β^2/2) J] with z a l j
    change r102OrdinaryMark β L z = (β^2/2)*L z at l
    change r102OrdinaryMark β J z = (β^2/2)*J z at j
    rw [l,j]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  have hAbs : ∀ᵐ z ∂clock2, |U z-C z|=U z-C z := by
    filter_upwards [ae_clock] with z hz
    change |r102CircleDyad β gHigh z-r102CircleDyad β gLow z| =
      r102CircleDyad β gHigh z-r102CircleDyad β gLow z
    rw [← low.feynman_kac z hz.1 hz.2,← high.feynman_kac z hz.1 hz.2]
    exact abs_of_nonneg (sub_nonneg.mpr
      (r102_ring_cov_monotone hg hb hMarkL hMarkLJ hz.1 hz.2))
  have evenDyad {f : ℝ → ℝ} (he : Function.Even f) (z : ℝ × ℝ) :
      r102CircleDyad β f z.swap=r102CircleDyad β f z := by
    unfold r102CircleDyad
    rw [show β*(z.swap.1-z.swap.2) = -(β*(z.1-z.2)) by simp only [Prod.swap]; ring, he]
  have hsym : ∀ᵐ z ∂clock2, max 0 (J z-L z)=max 0 (J z.swap-L z.swap) :=
    r102_positive_contrast_symmetric high.bath_rep low.bath_rep
      (evenDyad high.bath_even) (evenDyad low.bath_even)
  have hCmp : ∀ᵐ z ∂clock2, U z-C z ≤ β^2*squareTriple clock C W U z := by
    filter_upwards [ae_clock] with z hz
    have hr := r102_actual_ordinary_mixed_comparison hg hb (0 : ℝ) hJ hL hsym hz.1 hz.2
    rw [r102_ring_zero_bias_connected hg hb _ hz.1 hz.2,
      high.feynman_kac z hz.1 hz.2, low.feynman_kac z hz.1 hz.2] at hr
    refine hr.trans_eq ?_
    apply congrArg (β^2 * ·)
    apply integral_congr_ae
    filter_upwards [ae_clock,low.bath_rep,high.bath_rep] with y hy al aj
    rw [r102_ring_zero_bias_connected hg hb _ (y := (y.2,z.2)) hy.2 hz.2,aj,al,
      low.feynman_kac (z.1,y.1) hz.1 hy.1, high.feynman_kac (y.2,z.2) hy.2 hz.2]
    change C (z.1,y.1) * max 0 (W y) * U (y.2,z.2) = _
    have hW : 0 ≤ W y := sub_nonneg.mpr (ord _)
    rw [max_eq_right hW]
  obtain ⟨hti,hte⟩ := whole_clock_current_integral clock cw (r102_circle_dyad_meas wm) wi uw hc hδ
  have hCmpInt : (∫ z, |U z-C z| ∂clock2) ≤ β^2*(c*δ*(∫ z,U z ∂clock2)) := by
    rw [integral_congr_ae hAbs, ← hte, ← integral_const_mul]
    exact integral_mono_ae (ui.sub ci) (hti.const_mul _) hCmp
  let d (t : ℝ) := |gHigh t-gLow t|
  have pd : Function.Periodic d β := by
    intro t
    change |gHigh (t+β)-gLow (t+β)| = |gHigh t-gLow t|
    rw [high.correl_periodic, low.correl_periodic]
  have di : Integrable (r102CircleDyad β d) clock2 := (ui.sub ci).abs
  have hm : β*(∫ z, |U z-C z| ∂clock2) = ∫ t in 0..β, d t :=
    physical_dyad_full_mass hb pd di
  have hmu : β*(∫ z,U z ∂clock2) = ∫ t in 0..β, gHigh t :=
    physical_dyad_full_mass hb high.correl_periodic ui
  rw [← hm, ← hmu]
  apply (mul_le_mul_of_nonneg_left hCmpInt hb.le).trans_eq
  dsimp only [c,δ]
  field_simp [hb.ne']
  ring

end SK.ActualTerminal

#print axioms SK.ActualTerminal.original_ring_bath_cutoff_lipschitz
