module

public import SKMehlerCoherentGram
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

private theorem ext_all_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : mgf id μ = mgf id ν)
    (hi : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t*x)) μ) : μ = ν := by
  have hmass : μ.real univ = ν.real univ := by
    simpa only [mgf_zero'] using congrFun he 0
  have hm {η : Measure ℝ} [IsFiniteMeasure η] : η = 0 ↔ η.real univ = 0 := by
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]
  have hz : μ = 0 ↔ ν = 0 := (hm (η:=μ)).trans (hmass ▸ (hm (η:=ν)).symm)
  have hU : integrableExpSet id μ = univ := eq_univ_of_forall hi
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact (eqOn_complexMGF_of_mgf' he hz) (by simp [hU])

private theorem finite_of_real_density {f : ℝ → ℝ}
    (hf : Integrable f volume) (hp : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hp)).mpr hf)

private theorem exp_density_integrable {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hp : ∀ x, 0 ≤ f x) (t : ℝ)
    (hi : Integrable (fun x => f x * Real.exp (t*x)) volume) :
    Integrable (fun x => Real.exp (t*x)) (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  refine (integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal (ae_of_all _ ?_)).mpr ?_
  · intro x
    exact ENNReal.ofReal_lt_top
  · simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hi

private theorem exp_density_integral {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hp : ∀ x, 0 ≤ f x) (t : ℝ) :
    mgf id (volume.withDensity (fun x => ENNReal.ofReal (f x))) t =
      ∫ x, f x * Real.exp (t*x) := by
  unfold mgf
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, id_eq]

/-- All real two-sided Laplace probes determine a real L¹ spatial density,
when every stated probe is integrable. -/
theorem density_zero_of_laplace_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, Integrable (fun x => f x * Real.exp (t*x)) volume)
    (hz : ∀ t : ℝ, (∫ x, f x * Real.exp (t*x)) = 0) : f =ᵐ[volume] 0 := by
  have hI : Integrable f volume := by simpa using hf 0
  let fp (x : ℝ) := max (f x) 0
  let fn (x : ℝ) := max (-f x) 0
  have hp (x : ℝ) : 0 ≤ fp x := le_max_right _ _
  have hn (x : ℝ) : 0 ≤ fn x := le_max_right _ _
  have hmP : AEMeasurable fp volume := hI.pos_part.aemeasurable
  have hmN : AEMeasurable fn volume := hI.neg_part.aemeasurable
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (fp x))
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (fn x))
  let hμ : IsFiniteMeasure μ := finite_of_real_density hI.pos_part hp
  let hν : IsFiniteMeasure ν := finite_of_real_density hI.neg_part hn
  have hPt (t x : ℝ) : fp x * Real.exp (t*x) = max (f x * Real.exp (t*x)) 0 := by
    unfold fp
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le, zero_mul]
  have hNt (t x : ℝ) : fn x * Real.exp (t*x) = max (-(f x * Real.exp (t*x))) 0 := by
    unfold fn
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le, zero_mul, neg_mul]
  have hPI (t : ℝ) : Integrable (fun x => fp x * Real.exp (t*x)) volume := by
    simp_rw [hPt]
    exact (hf t).pos_part
  have hNI (t : ℝ) : Integrable (fun x => fn x * Real.exp (t*x)) volume := by
    simp_rw [hNt]
    exact (hf t).neg_part
  have hreal (x : ℝ) : fp x - fn x = f x := by
    by_cases hh : 0 ≤ f x
    · simp [fp,fn,max_eq_left hh,max_eq_right (neg_nonpos.mpr hh)]
    · simp [fp,fn,max_eq_right (le_of_not_ge hh),max_eq_left (neg_nonneg.mpr (le_of_not_ge hh))]
  have hM : mgf id μ = mgf id ν := by
    funext t
    rw [show mgf id μ t = _ from exp_density_integral hmP hp t,
      show mgf id ν t = _ from exp_density_integral hmN hn t]
    apply sub_eq_zero.mp
    rw [← integral_sub (hPI t) (hNI t)]
    simpa only [←sub_mul,hreal] using hz t
  have hmeasure : μ = ν := ext_all_mgf hM (fun t => exp_density_integrable hmP hp t (hPI t))
  have hR1 : μ.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (fp x) :=
    Measure.rnDeriv_withDensity₀ _ hmP.ennreal_ofReal
  have hR2 : ν.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (fn x) :=
    Measure.rnDeriv_withDensity₀ _ hmN.ennreal_ofReal
  rw [hmeasure] at hR1
  filter_upwards [hR1,hR2] with x hx hy
  have hq : fp x = fn x := by
    simpa only [ENNReal.toReal_ofReal (hp x), ENNReal.toReal_ofReal (hn x)] using
      congrArg ENNReal.toReal (hx.symm.trans hy)
  change f x = 0
  linarith only [hreal x,hq]

/-- In the actual Lebesgue L² space the physical coherent/Hermite probes are
total: a square-integrable real wavefunction orthogonal to all of them vanishes. -/
theorem coherent_total {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (horth : ∀ z : ℝ, (∫ x, f x * coherentTest Ω z x) = 0) : f =ᵐ[volume] 0 := by
  let g (x : ℝ) := f x * Real.exp (-Ω*x^2/2)
  have hE (t x : ℝ) : g x * Real.exp (t*x) =
      Real.exp (Ω*(t/Ω)^2/4) * (f x * coherentTest Ω (t/Ω) x) := by
    unfold g coherentTest
    rw [mul_assoc, ←Real.exp_add, ←mul_left_comm (f x), ←Real.exp_add]
    congr 2
    field_simp [hΩ.ne']
    ring
  have h1 (t : ℝ) : Integrable (fun x => g x * Real.exp (t*x)) volume := by
    simp_rw [hE]
    exact (hf.integrable_mul (coherent_memLp hΩ (t/Ω))).const_mul _
  have h2 (t : ℝ) : (∫ x, g x * Real.exp (t*x)) = 0 := by
    simp_rw [hE,integral_const_mul,horth,mul_zero]
  filter_upwards [density_zero_of_laplace_zero h1 h2] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'

#print axioms density_zero_of_laplace_zero
#print axioms coherent_total

end SK.PhysicalRenewal.Mehl
