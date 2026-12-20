module
public import SKClonePanelPhysicalTilt
public import SKCloneOriginalSiteMoments
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {Γ β : ℝ}

theorem clone_site_actual_marked_measure_meas (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    Measurable (clonePanelMarked (n:=n) Γ β a K) := by
  have := free_prob hΓ hβ n
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [clonePanelMarked,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS]
  refine ((volume_meas hΓ hβ n 1 a K).inv.ennreal_ofReal).mul ?_
  exact (weight_joint n β 1 a K).ennreal_ofReal.lintegral_prod_right'

theorem clone_site_actual_product_measure_meas {R : Type*} [Fintype R]
    (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    Measurable (fun g : Sample n => Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)) := by
  have hP (g : Sample n) (i : R) : IsProbabilityMeasure ((fun _ : R=>clonePanelMarked Γ β a K g) i) :=
    clone_panel_marked_probability hΓ hβ a K g
  have (g : Sample n) : IsProbabilityMeasure (Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)) :=
    inferInstance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨S,hS,rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _=>
    (Measure.measurable_coe (show MeasurableSet (S i) from hS i (mem_univ _))).comp (clone_site_actual_marked_measure_meas hΓ hβ a K)

def cloneActualMarkedReplicasKernel (R : Type*) [Fintype R]
    (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) : Kernel (Sample n) (R→History n) :=
  ⟨fun g=>Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g),
    clone_site_actual_product_measure_meas hΓ hβ a K⟩

instance cloneActualMarkedReplicasKernel_markov (R : Type*) [Fintype R]
    (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    IsMarkovKernel (cloneActualMarkedReplicasKernel (n:=n) R hΓ hβ a K) := by
  constructor
  intro g
  have (i : R) : IsProbabilityMeasure ((fun _ : R=>clonePanelMarked Γ β a K g) i) :=
    clone_panel_marked_probability hΓ hβ a K g
  change IsProbabilityMeasure (Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g))
  infer_instance

theorem clone_original_site_moment_meas {R ι : Type*} [Fintype ι]
    (β : ℝ) (r : ι→R) (i : Fin n) : Measurable (fun p : R→History n=>cloneOriginalSiteMoment β r p i) := by
  apply Finset.measurable_fun_prod
  intro a _
  exact (mean_tame β i).1.comp (measurable_pi_apply (r a))

theorem clone_original_site_moment_cap {R ι : Type*} [Fintype ι]
    (β : ℝ) (r : ι→R) (i : Fin n) (p : R→History n) :
    |cloneOriginalSiteMoment β r p i|≤1 := by
  rw [cloneOriginalSiteMoment,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun a _=>mean_abs β i (p (r a)))

end SK
end
end
#print axioms SK.clone_site_actual_marked_measure_meas
#print axioms SK.clone_site_actual_product_measure_meas
