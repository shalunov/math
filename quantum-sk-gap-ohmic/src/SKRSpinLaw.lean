module
public import SKRProcess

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

def thermalTilt (Γ : ℝ) (hb : 0 < β) (D : Kern) (q y : ℝ) :=
  (freeLoops 1 Γ β).tilted (fun p => y*timeMean β 0 p +
    β^2/2 * inner ℝ (D - q • probeMark hb 0) (Qblock β p))

theorem thermal_identification (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (q y : ℝ) :
    thermalTilt Γ hb D q y = conditionalSite Γ β (shiftedMark (β^2/4) 0 D) q y := by
  have := free_prob hg hb 1
  unfold thermalTilt conditionalSite
  rw [← tilt_reweight (spin_bounded ..)]
  congr 1
  funext p
  rw [spinExp,shiftedMark,zero_add,real_inner_smul_left,inner_sub_left,real_inner_smul_left]
  have z : inner ℝ (probeMark hb 0) (Qblock β p) = timeMean β 0 p * timeMean β 0 p :=
    static_unit hb p p
  rw [z]
  ring

def thermalStationary (Γ : ℝ) (hb : 0 < β) (D : Kern) :=
  ∀ q y : ℝ,
    let μ := thermalTilt Γ hb D q y
    IsProbabilityMeasure μ ∧
    ∀ a ∈ Set.Icc 0 β,
      (∫ p, spin p 0 a ∂μ) = printedTerminalMean Γ β (shiftedMark (β^2/4) 0 D) q y ∧
      let τ : Set.Icc (0:ℝ) β → ℝ := Subtype.val
      μ.map (recordPins τ) = μ.map (recordPins (cutAt β a ∘ τ))

theorem thermal_stationary (hg : 0 ≤ Γ) (g : GridGood Γ hb w)
    (e : unitProfile Γ hb w =ᵐ[clock2] D) : thermalStationary Γ hb D := by
  intro q y
  dsimp only
  rw [thermal_identification hg]
  refine ⟨conditional_prob hg hb _ _ _,fun a ha => ⟨stationary_mean hg g e _ _ ha,?_⟩⟩
  rw [← native_site_identification hg hb]
  exact conditional_process hg g e q y ha

theorem thermal_connected (hg : 0 ≤ Γ) (b : retainedMark Γ hb D w)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (c : AdmissibleTop hb D α z)
    (p : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X)
    {η : ℝ → ProbabilityMeasure ℝ} (f : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η)
    (hs : s ∈ Set.Icc 0 β) (ht : t ∈ Set.Icc 0 β) :
    profile Γ hb w |s-t| - z.val =
      ∫ y, spinConnected (thermalTilt Γ hb D z.val y) s t ∂(η z.val).toMeasure := by
  simp_rw [thermal_identification hg]
  exact minimizing_connected hg b.1 b.2.2.1 p c f b.2.2.2.1 hs ht

-- REPORTS
end SK
end
end
#check SK.thermal_identification
#print axioms SK.thermal_identification
#check SK.thermal_stationary
#print axioms SK.thermal_stationary
#check SK.thermal_connected
#print axioms SK.thermal_connected
