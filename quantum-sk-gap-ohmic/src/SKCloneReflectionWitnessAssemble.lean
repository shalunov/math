module
public import SKCloneReflectionTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bounded nonlinear witness assembly for a single same-law
retained triple panel. The positive expectation and present
pointwise coincidences supply almost sure, not merely averaged,
reflected quadratic positivity. -/
theorem clone_reflect_joint_witness_ae (b : I→ℝ) (H : Ω→CloneReflectSide×(I×I)→ℝ)
    (hH : Measurable H) (hb : ∀ x j,|H x j|≤1)
    (he : ∀ᵐ x ∂μ,∀ s j,H x (s,j)=H x (.cross,j))
    (hpos : 0≤∫ x,cloneReflectTest b (H x) ∂μ) :
    ∀ᵐ x ∂μ,0≤reflectPanelQuad b (fun j=>H x (.cross,j)) := by
  let X (x : Ω) := reflectPanelQuad b (fun j=>H x (.cross,j))
  let C := cloneReflectMass b
  have hcap (x : Ω) : |X x|≤C := clone_reflect_quad_cap b _ (fun j=>hb x (.cross,j))
  have hE (i j : I) : Measurable (fun x : Ω=>H x (.cross,(i,j))) :=
    (measurable_pi_apply ((.cross,(i,j)) : CloneReflectSide×(I×I))).comp hH
  have hM (i j : I) : Measurable (fun x : Ω=>b i*b j*H x (.cross,(i,j))) :=
    measurable_const.mul (hE i j)
  have hX : Measurable X := by
    unfold X reflectPanelQuad
    exact Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _ (fun j _=>hM i j))
  have hY : Measurable (fun x=>negativePartReal (X x)) := by
    unfold negativePartReal
    exact (measurable_const : Measurable (fun _ : Ω=>(0:ℝ))).max hX.neg
  have hI : Integrable (fun x=>(negativePartReal (X x))^3) μ := by
    refine (integrable_const (C^3)).mono' (hY.pow_const (3:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((clone_reflect_negpart_cap _).trans (hcap x)) _
  have e : (fun x=>cloneReflectTest b (H x)) =ᵐ[μ]
      (fun x=>(negativePartReal (X x))^2*X x) := by
    filter_upwards [he] with x hx
    have h1 : (fun j=>H x (.forward,j))=(fun j=>H x (.cross,j)) := funext (hx .forward)
    have h2 : (fun j=>H x (.reflected,j))=(fun j=>H x (.cross,j)) := funext (hx .reflected)
    unfold cloneReflectTest X
    rw [h1,h2,pow_two]
  apply ae_reflection_from_self_test hI
  rwa [← integral_congr_ae e]

end SK
end
end
#print axioms SK.clone_reflect_joint_witness_ae
