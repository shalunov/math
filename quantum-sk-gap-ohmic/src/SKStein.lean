module
public import SKForestInput

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open ProbabilityTheory
theorem standard_score (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 x * (-x)) x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  have q := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹)
  convert q using 1
  all_goals first | rfl | (simp only [Pi.neg_apply,Pi.pow_apply];ring)

theorem normal_int {f : ℝ → ℂ} (h : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x • f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
  simpa using h

theorem stein {f g : ℝ → ℂ} (df : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1))
    (hp : Integrable (fun x : ℝ => (x : ℂ) * f x) (gaussianReal 0 1)) :
    (∫ x, (x : ℂ) * f x ∂gaussianReal 0 1) = ∫ x, g x ∂gaussianReal 0 1 := by
  have hd (x : ℝ) : HasDerivAt (fun t => gaussianPDFReal 0 1 t • f t)
      (gaussianPDFReal 0 1 x • g x - gaussianPDFReal 0 1 x • ((x:ℂ) * f x)) x := by
    convert (standard_score x).smul (df x) using 1
    all_goals first | rfl | (simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg]; ring)
  have q := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((normal_int hg).sub (normal_int hp)) (normal_int hf)
  rw [integral_sub (normal_int hg) (normal_int hp)] at q
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact (sub_eq_zero.mp q).symm

def resample (e : Pair n) (p : Bonds n × ℝ) : Bonds n :=
  fun i => if i = e then p.2 else p.1 i

theorem resample_law (e : Pair n) :
    MeasurePreserving (resample e) ((bondLaw n).prod (gaussianReal 0 1)) (bondLaw n) := by
  have hm : Measurable (resample e) := by
    apply measurable_pi_lambda
    intro i;unfold resample;split <;> fun_prop
  refine ⟨hm,Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  let r := fun i => if i = e then (Set.univ : Set ℝ) else s i
  have he : (resample e ⁻¹' Set.univ.pi s) = (Set.univ.pi r) ×ˢ (s e) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,resample,r]
    constructor
    · intro h
      refine ⟨fun i => ?_,by simpa using h e⟩
      by_cases hi : i = e
      · simp [hi]
      · simpa [hi] using h i
    · rintro ⟨h,g⟩ i
      by_cases hi : i = e
      · simpa [hi] using g
      · simpa [hi] using h i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.prod_prod,bondLaw,Measure.pi_pi]
  conv_rhs => rw [← Finset.prod_erase_mul _ _ (mem_univ e)]
  rw [← Finset.prod_erase_mul _ (fun i => gaussianReal 0 1 (r i)) (mem_univ e)]
  simp only [show r e = Set.univ by simp [r],measure_univ,mul_one]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [r,(mem_erase.mp hi).1]

-- REPORTS
end SK
end
end
#check SK.standard_score
#print axioms SK.standard_score
#check SK.normal_int
#print axioms SK.normal_int
#check SK.stein
#print axioms SK.stein
#check SK.resample_law
#print axioms SK.resample_law
