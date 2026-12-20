module
public import SKCloneSplitTilt
public import SKCloneActualReplicaKernel
public import Mathlib.Probability.Kernel.Composition.Comp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {I A B C : Type*} [Fintype I]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Product of Markov kernels, retaining the coordinate of each
post-split state rather than averaging its parent bias. -/
def clonePiKernel (κ : I→Kernel A B) [∀ i,IsMarkovKernel (κ i)] :
    Kernel (I→A) (I→B) :=
  ⟨fun x=>Measure.pi (fun i=>κ i (x i)), by
    have (x : I→A) : IsProbabilityMeasure (Measure.pi (fun i=>κ i (x i))) := by
      have (i : I) : IsProbabilityMeasure (κ i (x i)) := inferInstance
      infer_instance
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨S,hS,rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _=>
      ((κ i).measurable_coe (hS i (mem_univ i))).comp (measurable_pi_apply i)⟩

instance clonePiKernel_markov (κ : I→Kernel A B) [∀ i,IsMarkovKernel (κ i)] :
    IsMarkovKernel (clonePiKernel κ) := by
  constructor
  intro x
  change IsProbabilityMeasure (Measure.pi (fun i=>κ i (x i)))
  have (i : I) : IsProbabilityMeasure (κ i (x i)) := inferInstance
  infer_instance

/-- Successive independent copied transitions really give the
product law of the scalar transitions composed through all clocks. -/
theorem clone_pi_kernel_comp (κ : I→Kernel A B) (η : I→Kernel B C)
    [∀ i,IsMarkovKernel (κ i)] [∀ i,IsMarkovKernel (η i)] :
    (clonePiKernel η ∘ₖ clonePiKernel κ) = clonePiKernel (fun i=>η i ∘ₖ κ i) := by
  ext x E hE
  have H : (clonePiKernel η ∘ₖ clonePiKernel κ) x =
      Measure.pi (fun i=>(η i ∘ₖ κ i) (x i)) := by
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Kernel.comp_apply' _ _ _ (MeasurableSet.univ_pi hS)]
    change (∫⁻ y : I→B, Measure.pi (fun i=>η i (y i)) (Set.univ.pi S)
        ∂Measure.pi (fun i=>κ i (x i))) = ∏ i,(η i ∘ₖ κ i) (x i) (S i)
    have hc (i : I) := Kernel.comp_apply' (η i) (κ i) (x i) (hS i)
    simp_rw [Measure.pi_pi,hc]
    let F : I→B→ℝ≥0∞ := fun i y=>η i y (S i)
    have hF (i : I) : Measurable (F i) := (η i).measurable_coe (hS i)
    have hind : iIndepFun (fun i (y : I→B)=>F i (y i))
        (Measure.pi (fun i=>κ i (x i))) := iIndepFun_pi (fun i=>(hF i).aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (y : I→B)=>F i (y i)) hind (fun i=>(hF i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    exact (measurePreserving_eval (fun i=>κ i (x i)) i).lintegral_comp (hF i)
  exact congrArg (fun ν : Measure (I→C)=>ν E) H

end SK
end
end
#print axioms SK.clone_pi_kernel_comp
