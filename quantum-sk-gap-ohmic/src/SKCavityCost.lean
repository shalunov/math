module
public import SKCavityScale

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem cavity_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Sample n) :
    IsProbabilityMeasure (cavityBath Γ β X g) := bath_prob hg hb ..

theorem cavity_law (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {g : Sample n} (u : g ∉ energyOut n) :
    cavityBath Γ β X g = reweight (correctedLaw Γ β X g) (cavityDelta β g) := by
  have a := corrected_prob hg hb X g
  have b := cavity_prob hg hb X g
  have h : Tame (cavityDelta β g) := ⟨cavity_delta_meas β g,_,cavity_control u hb⟩
  have i := reweight_prob (correctedLaw Γ β X g) h
  apply Measure.ext
  intro A m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (cavityBath Γ β X g).real A = (reweight _ _).real A
  rw [cavityBath,bath_real hg hb _ _ _ _ m,reweight_real h m,← integral_indicator m (f:=fun p => Real.exp (cavityDelta β g p)),expoZ,
    correctedLaw,bath_integral hg hb,bath_integral hg hb]
  have e (p : History n) :
      pathWeight β 1 (-(β^2/4)) X g p * A.indicator (fun y => Real.exp (cavityDelta β g y)) p =
      A.indicator (pathWeight β (cavityAmp n) (-(cavityAmp n ^ 2*β^2/4)) X g) p := by
    by_cases l : p ∈ A <;> simp only [l,Set.indicator_of_mem,Set.indicator_of_notMem,
      not_false_eq_true,mul_zero,cavity_weight]
  simp_rw [e,cavity_weight]
  rw [integral_indicator m,div_div_div_cancel_right₀ (volume_pos hg hb 1 (-(β^2/4)) X g).ne']
  rfl

theorem cavity_cost (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {g : Sample n} (u : g ∉ energyOut n) :
    Costs (cavityBath Γ β X g) (correctedLaw Γ β X g) (2*cavityCost β) := by
  have := corrected_prob hg hb X g
  rw [cavity_law hg hb X u]
  exact reweight_cost _ ⟨cavity_delta_meas β g,_,cavity_control u hb⟩ (cavity_control u hb)

theorem perturbed_cost (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {g : Sample n} (u : g ∉ energyOut n)
    {V : History n → ℝ} (m : Measurable V) {b : ℝ} (v : ∀ p, |V p| ≤ b) :
    Costs (reweight (cavityBath Γ β X g) V) (correctedLaw Γ β X g)
      (2*b+2*cavityCost β) := by
  have := cavity_prob hg hb X g
  exact cost_chain (reweight_cost _ ⟨m,b,v⟩ v) (cavity_cost hg hb X u)

-- REPORTS
end SK
end
end
#check SK.cavity_prob
#print axioms SK.cavity_prob
#check SK.cavity_law
#print axioms SK.cavity_law
#check SK.cavity_cost
#print axioms SK.cavity_cost
#check SK.perturbed_cost
#print axioms SK.perturbed_cost
