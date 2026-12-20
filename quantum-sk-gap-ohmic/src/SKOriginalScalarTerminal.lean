module
public import SKRingInsertion
public import SKStaticCoordinate
public import SKScalarTerminalResponse

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK

def printedScalarTerminal (Γ β : ℝ) (X : Kern) (T y : ℝ) : ℝ :=
  ScalarCascade.terminalValue (freeLoops 1 Γ β) (timeMean β (0:Fin 1))
    (localMark β X) (β^2*T) y

def printedTerminalMean (Γ β : ℝ) (X : Kern) (T y : ℝ) : ℝ :=
  ScalarCascade.terminalMean (freeLoops 1 Γ β) (timeMean β (0:Fin 1))
    (localMark β X) (β^2*T) y

theorem zero_scalar_terminal_value (Γ β : ℝ) (X : Kern) :
    printedScalarTerminal Γ β X 0 0 = ringFree Γ β X := by
  simp [printedScalarTerminal,ScalarCascade.terminalValue,ScalarCascade.terminalMass,
    ringFree,expoZ]

theorem at_one_site_static_probe {β : ℝ} (hb : 0<β) (p : History 1) :
    inner ℝ (probeMark hb 0) (Qblock β p) = (timeMean β (0:Fin 1) p)^2 := by
  rw [real_inner_comm,probe_pair]
  simp only [oscProbe,oscillator,abs_zero,thermal_zero,one_mul]
  have h : (∫ y, Qblock β p y ∂clock2) = staticCoord β (p,p) :=
    integral_congr_ae (cross_mem β p p).coeFn_toLp
  rw [h,static_formula]
  simp [pow_two]

/-- The source's full diagonal and its residual both enter before the
    last Wick cancellation. This proves the algebra after Gaussian
    integration; it does not select a Gibbs bath or a scalar law. -/
theorem actual_last_wick_terminal {β : ℝ} (hb : 0<β) (Γ : ℝ) (X ρ : Kern) (q y : ℝ) :
    Real.log (∫ p : History 1, Real.exp (y*timeMean β (0:Fin 1) p + localMark β X p -
        β^2*inner ℝ ρ (Qblock β p)/2) *
      Real.exp (β^2*inner ℝ (ρ-q • probeMark hb 0) (Qblock β p)/2)
      ∂freeLoops 1 Γ β) = printedScalarTerminal Γ β X q y := by
  unfold printedScalarTerminal ScalarCascade.terminalValue ScalarCascade.terminalMass
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [← Real.exp_add,inner_sub_left,real_inner_smul_left,at_one_site_static_probe]
  congr 1
  ring

theorem scalar_terminal_mass_one {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (X : Kern) {q T : ℝ}
    (hq : q≤T) (y : ℝ) :
    let Δ : ℝ≥0 := ⟨β^2*(T-q),mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq)⟩
    Real.log (∫ z, Real.exp (printedScalarTerminal Γ β X T z) ∂gaussianReal y Δ) =
      printedScalarTerminal Γ β X q y := by
  have := free_prob hg hb 1
  intro Δ
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have h := ScalarCascade.mass_one_terminal_value (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
    (mean_abs β (0:Fin 1)) hB (β^2*T) y Δ
  have eq : β^2*T-(Δ:ℝ)=β^2*q := by change β^2*T-β^2*(T-q)=β^2*q; ring
  rw [eq] at h
  exact h

theorem scalar_terminal_actual_mean {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (X : Kern) (T y : ℝ) :
    HasDerivAt (printedScalarTerminal Γ β X T) (printedTerminalMean Γ β X T y) y := by
  have := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  exact ScalarCascade.terminal_value_deriv (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
    (mean_abs β (0:Fin 1)) hB (β^2*T) y

theorem scalar_terminal_actual_score {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (X : Kern) (T : ℝ)
    {Δ : ℝ≥0} (hΔ : Δ ≠ 0) {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    let w := fun y => Real.exp (m * printedScalarTerminal Γ β X T y)
    let f := printedTerminalMean Γ β X T
    ScalarCascade.tiltedCovMean Δ w f x =
      (Δ:ℝ)*deriv (ScalarCascade.tiltedStat Δ w f) x := by
  have := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  exact ScalarCascade.terminal_covariance_score (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
    (mean_abs β (0:Fin 1)) hB (β^2*T) hΔ hm x

end SK
end
end
#print axioms SK.actual_last_wick_terminal
#print axioms SK.scalar_terminal_mass_one
#print axioms SK.scalar_terminal_actual_mean
#print axioms SK.scalar_terminal_actual_score
