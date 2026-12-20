module
public import SKCloneSplitForwardKernel
public import SKGaussLaplaceSlope

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I : Type} {A B C : Type*} [Fintype I]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- A measurable parameter-dependent normalized tilt followed by a
parameter-dependent physical update. -/
def cloneParamTiltMap (μ : Measure B) [IsProbabilityMeasure μ] (F : A×B→ℝ) (G : A×B→C)
    (hF : Measurable F) (hG : Measurable G) : Kernel A C :=
  ⟨fun x=>(μ.tilted (fun z=>F (x,z))).map (fun z=>G (x,z)), by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    let Z : A→ℝ := fun x=>∫ z,Real.exp (F (x,z)) ∂μ
    have hmZ : Measurable Z := hF.exp.stronglyMeasurable.integral_prod_right.measurable
    let w : A×B→ℝ≥0∞ := fun p=>ENNReal.ofReal (Real.exp (F p)/Z p.1)
    have hm : Measurable w := (hF.exp.div (hmZ.comp measurable_fst)).ennreal_ofReal
    let f : A×B→ℝ≥0∞ := (G ⁻¹' S).indicator w
    have hf : Measurable f := hm.indicator (hG hS)
    have e (x : A) :
        (μ.tilted (fun z=>F (x,z))).map (fun z=>G (x,z)) S = ∫⁻ z, f (x,z) ∂μ := by
      have hx : Measurable (fun z=>G (x,z)) := hG.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hx hS,tilted_apply' _ _ (hx hS),← lintegral_indicator (hx hS)]
      apply lintegral_congr
      intro z
      rfl
    simp_rw [e]
    exact hf.lintegral_prod_right'⟩

theorem clone_param_tilt_map_markov (μ : Measure B) [IsProbabilityMeasure μ]
    (F : A×B→ℝ) (G : A×B→C) (hF : Measurable F) (hG : Measurable G)
    (hp : ∀ x, Integrable (fun z=>Real.exp (F (x,z))) μ) :
    IsMarkovKernel (cloneParamTiltMap μ F G hF hG) := by
  constructor
  intro x
  have := isProbabilityMeasure_tilted (hp x)
  change IsProbabilityMeasure ((μ.tilted (fun z=>F (x,z))).map (fun z=>G (x,z)))
  exact ((Measure.isProbabilityMeasure_map_iff (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance)

def cloneScalarGaussianStep (F : ℝ→ℝ) (hF : Measurable F) (m r : ℝ) : Kernel ℝ ℝ :=
  cloneParamTiltMap (gaussianReal 0 1) (fun p=>m*F (p.1+r*p.2)) (fun p=>p.1+r*p.2)
    (measurable_const.mul (hF.comp (measurable_fst.add (measurable_const.mul measurable_snd))))
    (measurable_fst.add (measurable_const.mul measurable_snd))

theorem clone_gaussian_step_integrable {F : ℝ→ℝ} {C : ℝ} (hF : Measurable F)
    (hCap : ∀ y, |F y|≤C+|y|) (m r x : ℝ) :
    Integrable (fun z=>Real.exp (m*F (x+r*z))) (gaussianReal 0 1) := by
  refine (ScalarCascade.exp_abs_const_integrable (|m| * (C+|x|)) (|m| * |r|)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) 0 1).mono'
      (((measurable_const.mul (hF.comp
        (measurable_const.add (measurable_const.mul measurable_id)))).exp).aestronglyMeasurable)
      (ae_of_all _ fun z=>?_ )
  rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
  have ht : |x+r*z| ≤ |x|+|r| * |z| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
  calc
    _ ≤ |m*F (x+r*z)| := le_abs_self _
    _ = |m| * |F (x+r*z)| := abs_mul _ _
    _ ≤ |m| * (C+(|x|+|r| * |z|)) :=
      mul_le_mul_of_nonneg_left ((hCap _).trans (add_le_add le_rfl ht)) (abs_nonneg _)
    _ = _ := by ring

theorem clone_scalar_gaussian_step_markov {F : ℝ→ℝ} {C : ℝ}
    (hF : Measurable F) (hCap : ∀ y, |F y|≤C+|y|) (m r : ℝ) :
    IsMarkovKernel (cloneScalarGaussianStep F hF m r) := by
  apply clone_param_tilt_map_markov
  exact clone_gaussian_step_integrable hF hCap m r

/-- Below a literal common split, (m/d) times the (d)-clone
zero-tested continuation yields exactly the single scalar tilted
Gaussian update. No independence is asserted below the split. -/
theorem clone_true_common_gaussian_update {F : ℝ→ℝ}
    (hF : Measurable F) {d : ℕ} (hd : 0<d) (m r x : ℝ) :
    (((gaussianReal 0 1).tilted
      (fun z=>m/(d:ℝ)*(∑ _ : Fin d,F (x+r*z)))).map
        (fun z : ℝ=>fun _ : Fin d=>x+r*z)) =
      (cloneScalarGaussianStep F hF m r x).map (fun y : ℝ=>fun _ : Fin d=>y) := by
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  rw [clone_common_normalized_tilt (Nat.cast_ne_zero.mpr hd.ne')]
  change _ = (((gaussianReal 0 1).tilted (fun z=>m*F (x+r*z))).map
    (fun z=>x+r*z)).map (fun y : ℝ=>fun _ : Fin d=>y)
  have hdiag : Measurable (fun y : ℝ=>fun _ : Fin d=>y) :=
    Measurable.of_eval (fun _=>measurable_id)
  have hg : Measurable (fun z : ℝ=>x+r*z) := measurable_const.add (measurable_const.mul measurable_id)
  exact (Measure.map_map hdiag hg).symm

/-- Above the split, the actual independently driven Gaussian
vector update after the *joint* zero-tested normalized tilt is
exactly the product of the scalar tilted updates. -/
theorem clone_true_independent_gaussian_update {F : ℝ→ℝ} {C : ℝ}
    (hF : Measurable F) (hCap : ∀ y, |F y|≤C+|y|) (m r : ℝ) (x : I→ℝ) :
    (((white I).tilted (fun z=>m*∑ i,F (x i+r*z i))).map
        (fun z i=>x i+r*z i)) =
      Measure.pi (fun i : I=>cloneScalarGaussianStep F hF m r (x i)) := by
  let f (i : I) (z : ℝ) := m*F (x i+r*z)
  let g (i : I) (z : ℝ) := x i+r*z
  have hf (i : I) : Measurable (f i) :=
    measurable_const.mul (hF.comp (measurable_const.add (measurable_const.mul measurable_id)))
  have hg (i : I) : Measurable (g i) := measurable_const.add (measurable_const.mul measurable_id)
  have hint (i : I) : Integrable (fun z=>Real.exp (f i z)) (gaussianReal 0 1) :=
    clone_gaussian_step_integrable hF hCap m r (x i)
  have hm (i : I) : IsProbabilityMeasure (((gaussianReal 0 1).tilted (f i)).map (g i)) := by
    have := isProbabilityMeasure_tilted (hint i)
    exact ((Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).2 inferInstance)
  have (i : I) : SigmaFinite (((gaussianReal 0 1).tilted (f i)).map (g i)) :=
    by have := hm i; infer_instance
  change (((Measure.pi fun _ : I=>gaussianReal 0 1).tilted
    (fun z=>m*∑ i,F (x i+r*z i))).map (fun z i=>g i (z i))) =
      Measure.pi (fun i=>((gaussianReal 0 1).tilted (f i)).map (g i))
  simp_rw [Finset.mul_sum]
  rw [clone_split_normalized_tilt f hf hint]
  exact Measure.pi_map_pi (fun i=>(hg i).aemeasurable)

end SK
end
end
#print axioms SK.clone_true_common_gaussian_update
#print axioms SK.clone_true_independent_gaussian_update
