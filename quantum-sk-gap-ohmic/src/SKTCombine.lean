module
public import SKTStepOrder

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}




def incGaussian (s : ℝ) := gaussianReal 0 (NNReal.mk (s^2) (sq_nonneg s))

instance incGaussian_prob (s : ℝ) : IsProbabilityMeasure (incGaussian s) := by
  unfold incGaussian; infer_instance

theorem inc_law (s : ℝ) : MeasurePreserving (fun z => s*z)
    (gaussianReal 0 1) (incGaussian s) := by
  refine ⟨measurable_const.mul measurable_id,?_⟩
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  rfl

theorem inc_add (h : t^2 = a^2 + s^2) :
    (incGaussian a ∗ incGaussian s) = incGaussian t := by
  unfold incGaussian
  rw [gaussianReal_conv_gaussianReal,zero_add]
  congr 1
  exact NNReal.eq h.symm

theorem merge_integral (h : t^2 = a^2 + s^2) (x : ℝ)
    (m : Measurable F) (i : Integrable (fun z => F (x+t*z)) (gaussianReal 0 1)) :
    (∫ z, F (x+t*z) ∂gaussianReal 0 1) =
    ∫ z, ∫ w, F (x+a*z+s*w) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  let H := fun y => F (x+y)
  have e : Measurable H := m.comp (measurable_const.add measurable_id)
  have j := ((inc_law t).integrable_comp e.aestronglyMeasurable).mp i
  rw [← inc_add h] at j
  have g : Measurable (fun u => ∫ v, H (u+v) ∂incGaussian s) :=
    (show Measurable (Function.uncurry (fun u v => H (u+v))) from
      e.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  rw [sampled_integral (inc_law t) e,← inc_add h,integral_conv j,
    ← sampled_integral (inc_law a) g]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sampled_integral (inc_law s) (g:=fun v => H (a*z+v))
    (e.comp (measurable_const.add measurable_id))]
  simp only [H,add_assoc]

theorem combine_step (h : controlledLog C F) (p : 0 ≤ d) (q : t^2 = a^2 + s^2) :
    massStep d a (massStep d s F) = massStep d t F := by
  funext x
  have j := heat_step_bound h s p
  rcases p.eq_or_lt with e|e
  · subst d
    rw [step_mean j,step_mean h,merge_integral q x h.1 (light_int (heat_light_one h t x))]
    simp_rw [step_mean h]
  apply mul_left_cancel₀ e.ne'
  apply Real.exp_injective
  rw [step_mgf j _ _ e.ne',step_mgf h _ _ e.ne',
    merge_integral q x (F:=fun u => Real.exp (d*F u))
      (measurable_const.mul h.1).exp ((heat_light_one h t x).2 d)]
  simp_rw [step_mgf h _ _ e.ne']

theorem step_zero (d : ℝ) (F : ℝ → ℝ) : massStep d 0 F = F := by
  funext x
  simp only [massStep,zero_mul,add_zero,integral_const,probReal_univ,one_smul,Real.log_exp]
  split_ifs with e
  · rfl
  field_simp

-- REPORTS
end SK
end
end
#check SK.inc_law
#print axioms SK.inc_law
#check SK.inc_add
#print axioms SK.inc_add
#check SK.merge_integral
#print axioms SK.merge_integral
#check SK.combine_step
#print axioms SK.combine_step
#check SK.step_zero
#print axioms SK.step_zero
