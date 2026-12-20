module
public import SKCloneTerminalPanelContinuity
public import SKFForwardLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Micro
open scoped NNReal ENNReal Classical BoundedContinuousFunction
namespace SK

variable {I : Type} [Fintype I] {Γ β : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

def cloneTerminalPanelRead (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ)
    (B : (I→History 1)→ℝ) (y : ℝ) : ℝ :=
  ∫ p,B p ∂Measure.pi (fun _ : I=>cloneOriginalTerminalKernel hΓ hβ X T y)

theorem clone_terminal_panel_read_cap (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ)
    {B : (I→History 1)→ℝ} (hcap : ∀ p,|B p|≤1) (y : ℝ) :
    |cloneTerminalPanelRead hΓ hβ X T B y|≤1 := by
  have (i : I) : IsProbabilityMeasure (cloneOriginalTerminalKernel hΓ hβ X T y) := inferInstance
  unfold cloneTerminalPanelRead
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=1)
    (ae_of_all _ fun p=>by rw [Real.norm_eq_abs];exact hcap p)).trans_eq (by simp)

theorem clone_terminal_panel_weak_bias (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ)
    {B : (I→History 1)→ℝ} (hB : Measurable B) (hcap : ∀ p,|B p|≤1)
    {η : ℕ→ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ} (hη : Tendsto η atTop (𝓝 ρ)) :
    Tendsto (fun k=>∫ y,cloneTerminalPanelRead hΓ hβ X T B y ∂(η k).toMeasure)
      atTop (𝓝 (∫ y,cloneTerminalPanelRead hΓ hβ X T B y ∂ρ.toMeasure)) := by
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨cloneTerminalPanelRead hΓ hβ X T B,clone_original_terminal_panel_continuous hΓ hβ X T B hB hcap⟩
    2 (fun x y=>by
      rw [Real.dist_eq,sub_eq_add_neg]
      have hx := clone_terminal_panel_read_cap hΓ hβ X T hcap x
      have hy := clone_terminal_panel_read_cap hΓ hβ X T hcap y
      exact (abs_add_le ..).trans (by
        rw [abs_neg]
        change |cloneTerminalPanelRead hΓ hβ X T B x| + |cloneTerminalPanelRead hΓ hβ X T B y| ≤ 2
        linarith only [hx,hy]))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη F

/-- The finite-rail mixed terminal expectation at a common split
bias passes to the exact Pass12 forward marginal. This treats the
s >= q line of the original predictor after the unit-mass tail
has been integrated out (separate exact terminal law). It does
not add the pre-q conditional transition or the group pressure
identity. -/
theorem clone_pass12_after_top_terminal_predictor (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    {η : ℝ→ProbabilityMeasure ℝ} (hf : actualForward hΓ hβ X α η)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) {k : ℕ→ℕ} (hk : tracks k s)
    {B : (I→History 1)→ℝ} (hB : Measurable B) (hcap : ∀ p,|B p|≤1) :
    Tendsto (fun n=>∫ y,cloneTerminalPanelRead hΓ hβ X s B y
        ∂(forwardGrid hΓ hβ X α n (k n)).toMeasure)
      atTop (𝓝 (∫ y,cloneTerminalPanelRead hΓ hβ X s B y ∂(η s).toMeasure)) := by
  apply clone_terminal_panel_weak_bias hΓ hβ X s hB hcap
  apply hf
  rwa [clamp_own hs]

end SK
end
end
#print axioms SK.clone_pass12_after_top_terminal_predictor
