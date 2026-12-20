module
public import SKDRoute
public import SKDLane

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
variable {ξ : Measure T} [IsProbabilityMeasure ξ] {κ : Kernel T GramPoint} [IsMarkovKernel κ]
variable {Y : P → GramPoint → ℝ}

abbrev Reach (T P : Type) := (T × P) × GramSample

def unshifted (κ : Kernel T GramPoint) (P : Type) [MeasurableSpace P] :
    Kernel (T × P) GramPoint := ⟨fun x => κ x.1,κ.measurable.comp measurable_fst⟩

instance unshifted_markov (κ : Kernel T GramPoint) [IsMarkovKernel κ] (P : Type) [MeasurableSpace P] :
    IsMarkovKernel (unshifted κ P) :=
  ⟨fun z => show IsProbabilityMeasure (κ z.1) by infer_instance⟩

def drawnKernel (hg : 0 ≤ Γ) (hb : 0 < β) (κ : Kernel T GramPoint) [IsMarkovKernel κ]
    (h : Measurable (Function.uncurry Y)) : Kernel (T × P) GramPoint :=
  tiltedKernel (unshifted κ P) (fun z => rowW Γ hb Y z.2)
    ((rowW_meas hg hb h).comp
      (show Measurable (fun z : (T × P) × GramPoint => (z.1.2,z.2)) by fun_prop))

instance drawn_markov (hg : 0 ≤ Γ) (hb : 0 < β) (κ : Kernel T GramPoint) [IsMarkovKernel κ]
    (h : Measurable (Function.uncurry Y)) : IsMarkovKernel (drawnKernel hg hb κ h) := by
  exact tilted_is_markov _ _ _

def successorMeasure (hg : 0 ≤ Γ) (hb : 0 < β) (ξ : Measure T) (μ : Measure P)
    (κ : Kernel T GramPoint) [IsMarkovKernel κ] (h : Measurable (Function.uncurry Y)) :=
  ξ.prod μ ⊗ₘ streamKernel (drawnKernel hg hb κ h)

instance successor_probability (hg : 0 ≤ Γ) (hb : 0 < β) (h : Measurable (Function.uncurry Y)) :
    IsProbabilityMeasure (successorMeasure hg hb ξ μ κ h) := by
  unfold successorMeasure;infer_instance

def reachedTape (T : Type) (hb : 0 < β) (Y : P → GramPoint → ℝ) (r : Reach T P) :=
  gramTape hb (Y r.1.2) r.2

theorem reached_meas (T : Type) [MeasurableSpace T] (hb : 0 < β)
    (h : Measurable (Function.uncurry Y)) : Measurable (reachedTape T hb Y) :=
  ((gram_continuous_blocks hb).measurable.comp measurable_snd).prodMk
    (Measurable.of_eval fun i => h.comp (show Measurable
      (fun r : Reach T P => (r.1.2,r.2 i)) by fun_prop))

def successorLaw (hg : 0 ≤ Γ) (hb : 0 < β) (ξ : Measure T) [IsProbabilityMeasure ξ]
    (μ : Measure P) [IsProbabilityMeasure μ] (κ : Kernel T GramPoint) [IsMarkovKernel κ]
    (h : Measurable (Function.uncurry Y)) : ProbabilityMeasure BiasTape :=
  ⟨(successorMeasure hg hb ξ μ κ h).map (reachedTape T hb Y),
   ((Measure.isProbabilityMeasure_map_iff (reached_meas T hb h).aemeasurable).2 inferInstance)⟩

omit [IsProbabilityMeasure ξ] in
theorem normalized_successor (hg : 0 ≤ Γ) (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y) :
    ∀ᵐ t ∂ξ, ∀ᵐ g ∂μ,
      let W := rowW Γ hb Y g
      let ν := drawnKernel hg hb κ h (t,g)
      Integrable W (κ t) ∧ 1 ≤ (∫ b, W b ∂κ t) ∧ ν ≪ κ t ∧ κ t ≪ ν ∧
      ∀ F : GramPoint → ℝ, (∫ b, F b ∂ν) = (∫ b, W b * F b ∂κ t) / ∫ b, W b ∂κ t := by
  filter_upwards [v] with t w
  filter_upwards [(field_mass_control hg w).2] with g u
  have e : drawnKernel hg hb κ h (t,g) = weightedDraw (κ t) (rowW Γ hb Y g) :=
    tilted_on_valid (κ:=unshifted κ P) (W:=fun z => rowW Γ hb Y z.2) _ _ u
  dsimp only
  rw [e]
  exact ⟨u.2.1,weight_mass u,(weighted_equiv u).1,(weighted_equiv u).2,weight_integral u⟩

-- REPORTS
end SK
end
end
#check SK.reached_meas
#print axioms SK.reached_meas
#check SK.normalized_successor
#print axioms SK.normalized_successor
