module
public import SKDGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def probabilityPart (q r : Measure T) := if q Set.univ = 1 then q else r

theorem prob_part (q r : Measure T) [IsProbabilityMeasure r] :
    IsProbabilityMeasure (probabilityPart q r) := by
  unfold probabilityPart
  split
  next h => exact ⟨h⟩
  infer_instance

theorem weighted_meas {κ : Kernel P T} [IsMarkovKernel κ] {W : P → T → ℝ}
    (h : Measurable (Function.uncurry W)) :
    Measurable (fun x => weightedDraw (κ x) (W x)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [weightedDraw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS]
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)).measurable.inv.ennreal_ofReal.mul
    (Measurable.setLIntegral_kernel_prod_right (κ:=κ) (f:=fun x y => ENNReal.ofReal (W x y))
      h.ennreal_ofReal hS)

def tiltedKernel (κ : Kernel P T) [IsMarkovKernel κ] (W : P → T → ℝ)
    (h : Measurable (Function.uncurry W)) : Kernel P T :=
  ⟨fun x => probabilityPart (weightedDraw (κ x) (W x)) (κ x),by
    have v := weighted_meas (κ:=κ) h
    exact Measurable.ite (measurableSet_eq_fun
      ((Measure.measurable_coe MeasurableSet.univ).comp v) measurable_const) v κ.measurable⟩

instance tilted_is_markov (κ : Kernel P T) [IsMarkovKernel κ] (W : P → T → ℝ)
    (h : Measurable (Function.uncurry W)) : IsMarkovKernel (tiltedKernel κ W h) :=
  ⟨fun _ => prob_part _ _⟩

theorem tilted_on_valid {κ : Kernel P T} [IsMarkovKernel κ] {W : P → T → ℝ}
    (h : Measurable (Function.uncurry W)) (x : P) (u : usableWeight (κ x) (W x)) :
    tiltedKernel κ W h x = weightedDraw (κ x) (W x) := by
  have := weight_normalized u
  exact if_pos measure_univ

theorem finite_iid_meas (κ : Kernel P T) [IsMarkovKernel κ] (I : Type) [Fintype I] :
    Measurable (fun x => Measure.pi (fun _ : I => κ x)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨S,hS,rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe
    (show MeasurableSet (S i) from hS i (Set.mem_univ _))).comp κ.measurable

theorem stream_kernel_meas (κ : Kernel P T) [IsMarkovKernel κ] :
    Measurable (fun x => iidStream (κ x)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro E hE
  obtain ⟨s,S,hS,rfl⟩ := (mem_measurableCylinders E).mp hE
  have e (x : P) : iidStream (κ x) (cylinder s S) = (Measure.pi (fun _ : s => κ x)) S := by
    rw [cylinder,← Measure.map_apply (Finset.measurable_restrict s) hS,iidStream,
      Measure.infinitePi_map_restrict]
  simp_rw [e]
  exact (Measure.measurable_coe hS).comp (finite_iid_meas κ s)

def streamKernel (κ : Kernel P T) [IsMarkovKernel κ] : Kernel P (ℕ → T) :=
  ⟨fun x => iidStream (κ x),stream_kernel_meas κ⟩

instance stream_markov (κ : Kernel P T) [IsMarkovKernel κ] : IsMarkovKernel (streamKernel κ) :=
  ⟨fun x => show IsProbabilityMeasure (iidStream (κ x)) by infer_instance⟩

-- REPORTS
end SK
end
end
#check SK.prob_part
#print axioms SK.prob_part
#check SK.weighted_meas
#print axioms SK.weighted_meas
#check SK.tilted_on_valid
#print axioms SK.tilted_on_valid
#check SK.finite_iid_meas
#print axioms SK.finite_iid_meas
#check SK.stream_kernel_meas
#print axioms SK.stream_kernel_meas
