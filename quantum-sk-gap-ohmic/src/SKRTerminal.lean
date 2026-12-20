module
public import SKRRow
public import SKCloneTerminalFullLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

open ScalarCascade

omit [IsProbabilityMeasure μ] in
theorem tilt_reweight (h : Tame f) : μ.tilted f = reweight μ f := by
  rw [Measure.tilted,reweight,← withDensity_smul _ h.1.exp.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,expoZ,ENNReal.ofReal_mul (by positivity)]

theorem native_site_identification (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (q y : ℝ) :
    cloneOriginalTerminalKernel hg hb X q y = conditionalSite Γ β X q y := by
  have := free_prob hg hb 1
  have e : cloneTerminalAction (timeMean β (0:Fin 1)) (localMark β X) (β^2*q) y =
      spinExp β X q y := by
    funext p
    rw [cloneTerminalAction,spinExp,localMark,Nat.cast_one]
    ring
  change (freeLoops 1 Γ β).tilted (cloneTerminalAction _ _ _ _) = _
  rw [e,tilt_reweight (spin_bounded ..)]; rfl

theorem stationary_terminal_bind (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (r : unitProfile Γ hb w =ᵐ[clock2] D) (h : q ≤ u) (y : ℝ) :
    let X := shiftedMark (β^2/4) 0 D
    let Δ : ℝ≥0 := ⟨β^2*(u-q),mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)⟩
    let ν := ((gaussianReal y Δ).tilted (printedScalarTerminal Γ β X u)).bind
        (cloneOriginalTerminalKernel hg hb X u)
    ν = conditionalSite Γ β X q y ∧
    (∀ t ∈ Set.Icc 0 β, (∫ ξ, spin ξ 0 t ∂ν) = printedTerminalMean Γ β X q y) ∧
    ∀ a ∈ Set.Icc 0 β, ∀ l : List ℝ, (∀ t ∈ l, t ∈ Set.Icc 0 β) →
      (∫ ξ, pinWord l ξ ∂ν) = ∫ ξ, pinWord (l.map (cutAt β a)) ξ ∂ν := by
  intro X Δ ν
  have e : ν = conditionalSite Γ β X q y := (clone_original_terminal_actual_mass_one
    hg hb X h y).trans (native_site_identification hg hb X q y)
  rw [e]
  exact ⟨rfl,fun _ ht => stationary_mean hg j r q y ht,
    fun _ ha l i => conditional_word hg j r ha q y l i⟩

-- REPORTS
end SK
end
end
#check SK.tilt_reweight
#print axioms SK.tilt_reweight
#check SK.native_site_identification
#print axioms SK.native_site_identification
#check SK.stationary_terminal_bind
#print axioms SK.stationary_terminal_bind
