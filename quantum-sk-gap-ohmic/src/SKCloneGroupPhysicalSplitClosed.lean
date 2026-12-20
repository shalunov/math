module
public import SKCloneGroupNestedReadSmoke
public import SKClonePhysicalGroupCoreSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ}

theorem clone_physical_wind_linear_exact (a b : ℕ→ℝ) (j : ℕ) (z : Unit⊕Fin d→ℝ) (i : Fin d) :
    cloneWindLinear (clonePhysicalStaticDriver a b) j z i = a j*z (.inl ()) + b j*z (.inr i) := by
  unfold cloneWindLinear
  simp only [Fintype.sum_sum_type,clonePhysicalStaticDriver,Fintype.sum_unique,ite_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem clone_physical_white_common :
    MeasurePreserving (fun z : Unit⊕Fin d→ℝ=>z (.inl ())) (white (Unit⊕Fin d)) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : Unit⊕Fin d=>gaussianReal 0 1) (.inl ())

/-- Exact post-split normalized group step is the product of the
correct scalar posterior kernels, not Gaussian laws with independently
chosen parent biases. -/
theorem clone_physical_group_private_bias_update (b : ℕ→ℝ) (m : ℝ)
    {F : ℝ→ℝ} {C C' : ℝ} (hF : Measurable F) (hC : ∀ z,|F z|≤C+|z|)
    (hV : cloneVecControlled C' (fun x : Fin d→ℝ=>∑ i,F (x i))) (x : Fin d→ℝ) :
    let κ := cloneScalarGaussianStep F hF m (b 0)
    cloneGroupBiasKernel (clonePhysicalStaticDriver 0 b) m hV x =
      Measure.pi (fun i=>κ (x i)) := by
  intro κ
  let f (z : Unit⊕Fin d→ℝ) (i : Fin d) := z (.inr i)
  let L (z : Fin d→ℝ) (i : Fin d) := x i+b 0*z i
  let W (z : Fin d→ℝ) := m*∑ i,F (L z i)
  have hf : MeasurePreserving f (white (Unit⊕Fin d)) (white (Fin d)) := white_crop Sum.inr_injective
  have hL : Measurable L := measurable_pi_lambda _ fun i=>
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hW : Measurable W := measurable_const.mul (Finset.measurable_fun_sum _ fun i _=>
    hF.comp ((measurable_pi_apply i).comp hL))
  have e (z : Unit⊕Fin d→ℝ) :
      x+cloneWindLinear (clonePhysicalStaticDriver 0 b) 0 z=L (f z) := by
    funext i
    simp only [Pi.add_apply,clone_physical_wind_linear_exact,Pi.zero_apply,zero_mul,
      zero_add,L,f]
  change (((white (Unit⊕Fin d)).tilted
      (fun z=>m*∑ i,F ((x+cloneWindLinear (clonePhysicalStaticDriver 0 b) 0 z) i))).map
      (fun z=>x+cloneWindLinear (clonePhysicalStaticDriver 0 b) 0 z))=_
  simp_rw [e]
  change (((white (Unit⊕Fin d)).tilted (W ∘ f)).map (L ∘ f))=_
  rw [← Measure.map_map hL hf.measurable]
  refine (congrArg (Measure.map L) (clone_tilted_crop_map hf hW)).trans ?_
  exact clone_true_independent_gaussian_update hF hC m (b 0) x

/-- Exact below-split normalized covariance coordinates are
one common Gaussian increment with unchanged scalar tilt m. -/
theorem clone_physical_group_common_bias_update (a : ℕ→ℝ) (m : ℝ) (hd : 0<d)
    {F : ℝ→ℝ} {C' : ℝ} (hF : Measurable F)
    (hV : cloneVecControlled C' (fun x : Fin d→ℝ=>∑ i,F (x i))) (x : ℝ) :
    cloneGroupBiasKernel (clonePhysicalStaticDriver a 0) (m/(d:ℝ)) hV (fun _=>x) =
      (cloneScalarGaussianStep F hF m (a 0) x).map (fun y : ℝ=>fun _ : Fin d=>y) := by
  let f (z : Unit⊕Fin d→ℝ) := z (.inl ())
  let L (z : ℝ) (_ : Fin d) := x+a 0*z
  let W (z : ℝ) := (m/(d:ℝ))*∑ i,F (L z i)
  have hf : MeasurePreserving f (white (Unit⊕Fin d)) (gaussianReal 0 1) := clone_physical_white_common
  have hL : Measurable L := measurable_pi_lambda _ fun i=>
    measurable_const.add (measurable_const.mul measurable_id)
  have hW : Measurable W := measurable_const.mul (Finset.measurable_fun_sum _ fun i _=>
    hF.comp ((measurable_pi_apply i).comp hL))
  have e (z : Unit⊕Fin d→ℝ) :
      (fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver a 0) 0 z=L (f z) := by
    funext i
    simp only [Pi.add_apply,clone_physical_wind_linear_exact,Pi.zero_apply,zero_mul,
      add_zero,L,f]
  change (((white (Unit⊕Fin d)).tilted
    (fun z=>(m/(d:ℝ))*∑ i,F (((fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver a 0) 0 z) i))).map
    (fun z=>(fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver a 0) 0 z))=_
  simp_rw [e]
  change (((white (Unit⊕Fin d)).tilted (W ∘ f)).map (L ∘ f))=_
  rw [← Measure.map_map hL hf.measurable]
  refine (congrArg (Measure.map L) (clone_tilted_crop_map hf hW)).trans ?_
  exact clone_true_common_gaussian_update hF hd m (a 0) x

end SK
end
end
#print axioms SK.clone_physical_group_private_bias_update
#print axioms SK.clone_physical_group_common_bias_update
