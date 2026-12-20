module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

private theorem real_ext_all_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The true finite measures are determined by all real projected Laplace
probes. Each one-dimensional projection uses its actual moment law and
Banach characteristic-function uniqueness recombines the projections. -/
theorem measure_ext_projected_laplace {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ L : X →L[ℝ] ℝ, (∫ x, Real.exp (L x) ∂μ) = ∫ x, Real.exp (L x) ∂ν)
    (hi : ∀ L : X →L[ℝ] ℝ, Integrable (fun x => Real.exp (L x)) μ) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hLm : Measurable L := L.continuous.measurable
  let hμL := μ.isFiniteMeasure_map (⇑L)
  let hνL := ν.isFiniteMeasure_map (⇑L)
  have hm : mgf id (μ.map L) = mgf id (ν.map L) := by
    funext t
    unfold mgf
    let p (z : ℝ) := Real.exp (t*z)
    have hp : Continuous p := by unfold p; fun_prop
    change (∫ z, p z ∂μ.map L) = (∫ z, p z ∂ν.map L)
    rw [integral_map hLm.aemeasurable hp.aestronglyMeasurable,
      integral_map hLm.aemeasurable hp.aestronglyMeasurable]
    exact he (t • L)
  have hμi (t : ℝ) : Integrable (fun y : ℝ => Real.exp (t*y)) (μ.map L) := by
    have hc : Continuous (fun y : ℝ => Real.exp (t*y)) := by fun_prop
    exact (integrable_map_measure hc.aestronglyMeasurable hLm.aemeasurable).mpr (hi (t • L))
  have hmap : μ.map L = ν.map L := real_ext_all_mgf hm hμi
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,hmap]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem finite_density {m : Measure X} {f : X → ℝ}
    (hf : Integrable f m) (hp : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (m.withDensity (fun x => ENNReal.ofReal (f x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hp)).mpr hf)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem density_weight_integrable {m : Measure X} {f g : X → ℝ}
    (hf : AEMeasurable f m) (hp : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x * g x) m) :
    Integrable g (m.withDensity (fun x => ENNReal.ofReal (f x))) := by
  refine (integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal (ae_of_all _ ?_)).mpr ?_
  · intro x
    exact ENNReal.ofReal_lt_top
  · simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hi

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem density_weight_integral {m : Measure X} {f g : X → ℝ} (hf : AEMeasurable f m)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (f x))) = ∫ x, f x * g x ∂m := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

/-- Determination of a signed density by all actual linear Laplace probes.
The underlying sigma-finite reference measure may be Lebesgue or the
genuine occupation lattice counting law. -/
theorem density_zero_of_all_linear_laplace (m : Measure X) [SigmaFinite m] {f : X → ℝ}
    (hf : ∀ L : X →L[ℝ] ℝ, Integrable (fun x => f x * Real.exp (L x)) m)
    (hz : ∀ L : X →L[ℝ] ℝ, (∫ x, f x * Real.exp (L x) ∂m) = 0) : f =ᵐ[m] 0 := by
  have hI : Integrable f m := by simpa using hf 0
  let fp (x : X) := max (f x) 0
  let fn (x : X) := max (-f x) 0
  have hp (x : X) : 0 ≤ fp x := le_max_right _ _
  have hn (x : X) : 0 ≤ fn x := le_max_right _ _
  have hmP : AEMeasurable fp m := hI.pos_part.aemeasurable
  have hmN : AEMeasurable fn m := hI.neg_part.aemeasurable
  let μ : Measure X := m.withDensity (fun x => ENNReal.ofReal (fp x))
  let ν : Measure X := m.withDensity (fun x => ENNReal.ofReal (fn x))
  let hμ : IsFiniteMeasure μ := finite_density hI.pos_part hp
  let hν : IsFiniteMeasure ν := finite_density hI.neg_part hn
  have hPt (L : X →L[ℝ] ℝ) (x : X) : fp x * Real.exp (L x) = max (f x * Real.exp (L x)) 0 := by
    unfold fp
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le,zero_mul]
  have hNt (L : X →L[ℝ] ℝ) (x : X) :
      fn x * Real.exp (L x) = max (-(f x * Real.exp (L x))) 0 := by
    unfold fn
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le,zero_mul,neg_mul]
  have hPI (L : X →L[ℝ] ℝ) : Integrable (fun x => fp x * Real.exp (L x)) m := by
    simp_rw [hPt]; exact (hf L).pos_part
  have hNI (L : X →L[ℝ] ℝ) : Integrable (fun x => fn x * Real.exp (L x)) m := by
    simp_rw [hNt]; exact (hf L).neg_part
  have hreal (x : X) : fp x - fn x = f x := by
    by_cases hh : 0 ≤ f x
    · simp [fp,fn,max_eq_left hh,max_eq_right (neg_nonpos.mpr hh)]
    · simp [fp,fn,max_eq_right (le_of_not_ge hh),max_eq_left (neg_nonneg.mpr (le_of_not_ge hh))]
  have hM (L : X →L[ℝ] ℝ) : (∫ x, Real.exp (L x) ∂μ) = ∫ x, Real.exp (L x) ∂ν := by
    rw [show (∫ x, Real.exp (L x) ∂μ) = _ from density_weight_integral hmP hp,
      show (∫ x, Real.exp (L x) ∂ν) = _ from density_weight_integral hmN hn]
    apply sub_eq_zero.mp
    rw [← integral_sub (hPI L) (hNI L)]
    simpa only [←sub_mul,hreal] using hz L
  have hmeasure : μ = ν :=
    measure_ext_projected_laplace hM (fun L => density_weight_integrable hmP hp (hPI L))
  have hR1 : μ.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (fp x) :=
    Measure.rnDeriv_withDensity₀ _ hmP.ennreal_ofReal
  have hR2 : ν.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (fn x) :=
    Measure.rnDeriv_withDensity₀ _ hmN.ennreal_ofReal
  rw [hmeasure] at hR1
  filter_upwards [hR1,hR2] with x hx hy
  have hq : fp x = fn x := by
    simpa only [ENNReal.toReal_ofReal (hp x), ENNReal.toReal_ofReal (hn x)] using
      congrArg ENNReal.toReal (hx.symm.trans hy)
  change f x = 0
  linarith only [hreal x,hq]

#print axioms measure_ext_projected_laplace
#print axioms density_zero_of_all_linear_laplace

end SK.PhysicalRenewal.Mehl
