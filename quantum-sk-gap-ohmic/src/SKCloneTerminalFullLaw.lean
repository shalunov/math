module
public import SKCloneSplitForwardKernel
public import SKOriginalScalarTerminal

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK.ScalarCascade

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M A : Ω→ℝ}

def cloneTerminalAction (M A : Ω→ℝ) (s : ℝ) (y : ℝ) (p : Ω) :=
  y*M p+A p-s*(M p)^2/2

theorem clone_terminal_action_meas (hM : Measurable M) (hA : Measurable A) (s : ℝ) :
    Measurable (Function.uncurry (cloneTerminalAction M A s)) := by
  unfold Function.uncurry cloneTerminalAction
  fun_prop

theorem clone_terminal_mass_meas (hM : Measurable M) (hA : Measurable A) (s : ℝ) :
    Measurable (terminalMass μ M A s) :=
  ((clone_terminal_action_meas hM hA s).exp.stronglyMeasurable.integral_prod_right).measurable

def cloneTerminalKernel (μ : Measure Ω) [IsProbabilityMeasure μ] (M A : Ω→ℝ) (s : ℝ)
    (hM : Measurable M) (hA : Measurable A) : Kernel ℝ Ω :=
  ⟨fun y=>μ.tilted (cloneTerminalAction M A s y), by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [tilted_apply' _ _ hS]
    let F : ℝ×Ω→ℝ≥0∞ := fun z=>ENNReal.ofReal
      (Real.exp (cloneTerminalAction M A s z.1 z.2)/terminalMass μ M A s z.1)
    have hF : Measurable F :=
      ((clone_terminal_action_meas hM hA s).exp.div
        ((clone_terminal_mass_meas (μ:=μ) hM hA s).comp measurable_fst)).ennreal_ofReal
    exact hF.lintegral_prod_right'⟩

theorem clone_terminal_kernel_markov (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) {B : ℝ} (hB : ∀ p, |A p|≤B) (s : ℝ) :
    IsMarkovKernel (cloneTerminalKernel μ M A s hM hA) := by
  constructor
  intro y
  exact isProbabilityMeasure_tilted (terminal_param_integrable hM hA hcap hB s y)

set_option linter.unusedSectionVars false in
private theorem clone_terminal_gaussian_inner
    (s x : ℝ) (v : ℝ≥0) (p : Ω) :
    (∫⁻ y,ENNReal.ofReal (Real.exp (cloneTerminalAction M A s y p)) ∂gaussianReal x v) =
      ENNReal.ofReal (Real.exp (cloneTerminalAction M A (s-(v:ℝ)) x p)) := by
  have ha : Integrable (fun y=>Real.exp (M p*y)) (gaussianReal x v) :=
    integrable_exp_mul_gaussianReal (M p)
  have he : (fun y=>Real.exp (cloneTerminalAction M A s y p)) =
      fun y=>Real.exp (A p-s*(M p)^2/2)*Real.exp (M p*y) := by
    funext y
    rw [← Real.exp_add]
    unfold cloneTerminalAction
    congr 1
    ring
  have hi : Integrable (fun y=>Real.exp (cloneTerminalAction M A s y p)) (gaussianReal x v) := by
    rw [he]
    exact ha.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y=>(Real.exp_pos _).le),
    he,integral_const_mul]
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ:=x) (v:=v)) (M p)
  change (∫ y,Real.exp (M p*y) ∂gaussianReal x v)=_ at hmgf
  rw [hmgf,← Real.exp_add]
  unfold cloneTerminalAction
  congr 2
  ring

/-- At unit mass the true Gibbs expectation of every terminal loop
event survives Gaussian continuation with the corresponding quadratic
counterterm. This is equality of normalized measures, not only of
scalar terminal log partitions or first spin means. -/
theorem clone_terminal_full_mass_one (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) {B : ℝ} (hB : ∀ p, |A p|≤B)
    (s x : ℝ) (v : ℝ≥0) :
    ((gaussianReal x v).tilted (terminalValue μ M A s)).bind
      (cloneTerminalKernel μ M A s hM hA) =
        cloneTerminalKernel μ M A (s-(v:ℝ)) hM hA x := by
  ext S hS
  let K := cloneTerminalKernel μ M A s hM hA
  let Z := terminalMass μ M A s
  let z := terminalMass μ M A (s-(v:ℝ)) x
  let g := gaussianReal x v
  have hz : 0<z := terminal_positive hM hA hcap hB _ _
  have hZ (y : ℝ) : 0<Z y := terminal_positive hM hA hcap hB _ _
  have hlog (y : ℝ) : Real.exp (terminalValue μ M A s y)=Z y := Real.exp_log (hZ y)
  have hmean : (∫ y,Z y ∂g)=z := mass_one_terminal_heat hM hA hcap hB s x v
  have hdens : g.tilted (terminalValue μ M A s) =
      g.withDensity (fun y=>ENNReal.ofReal (Z y/z)) := by
    unfold Measure.tilted
    simp_rw [hlog,hmean]
  change (g.tilted (terminalValue μ M A s)).bind K S =
    μ.tilted (cloneTerminalAction M A (s-(v:ℝ)) x) S
  rw [Measure.bind_apply hS K.aemeasurable,hdens,
    lintegral_withDensity_eq_lintegral_mul₀
      (((clone_terminal_mass_meas (μ:=μ) hM hA s).div_const z).ennreal_ofReal.aemeasurable)
      ((K.measurable_coe hS).aemeasurable),
    tilted_apply' _ _ hS]
  have hm (y : ℝ) : K y S =
      ∫⁻ p in S,ENNReal.ofReal (Real.exp (cloneTerminalAction M A s y p)/Z y) ∂μ :=
    tilted_apply' _ _ hS
  change (∫⁻ y, ENNReal.ofReal (Z y/z) * K y S ∂g)=_
  simp_rw [hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he (y : ℝ) (p : Ω) :
      ENNReal.ofReal (Z y/z) *
          ENNReal.ofReal (Real.exp (cloneTerminalAction M A s y p)/Z y) =
        ENNReal.ofReal z⁻¹ * ENNReal.ofReal (Real.exp (cloneTerminalAction M A s y p)) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hZ y).le hz.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
    congr 1
    field_simp [(hZ y).ne',hz.ne']
  simp_rw [he]
  rw [lintegral_lintegral_swap
    (show AEMeasurable (Function.uncurry (fun y p=>ENNReal.ofReal z⁻¹ *
      ENNReal.ofReal (Real.exp (cloneTerminalAction M A s y p)))) (g.prod (μ.restrict S)) from
        (measurable_const.mul ((clone_terminal_action_meas hM hA s).exp.ennreal_ofReal)).aemeasurable)]
  apply lintegral_congr
  intro p
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    clone_terminal_gaussian_inner]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
  congr 1
  change z⁻¹*_= _/z
  ring

end SK.ScalarCascade

namespace SK

/-- Actual R102 one-spin law `π_{T,y}`, not a replacement kernel. -/
def cloneOriginalTerminalKernel {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ) :
    Kernel ℝ (History 1) :=
  @ScalarCascade.cloneTerminalKernel _ _ (freeLoops 1 Γ β)
    (free_prob hΓ hβ 1) (timeMean β (0:Fin 1)) (localMark β X) (β^2*T)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1

instance cloneOriginalTerminalKernel_markov {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ) :
    IsMarkovKernel (cloneOriginalTerminalKernel hΓ hβ X T) := by
  have := free_prob hΓ hβ 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  exact ScalarCascade.clone_terminal_kernel_markov (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB _

theorem clone_original_terminal_actual_mass_one {Γ β q T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hq : q≤T) (y : ℝ) :
    let Δ : ℝ≥0 := ⟨β^2*(T-q),mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq)⟩
    ((gaussianReal y Δ).tilted (printedScalarTerminal Γ β X T)).bind
      (cloneOriginalTerminalKernel hΓ hβ X T) =
        cloneOriginalTerminalKernel hΓ hβ X q y := by
  have := free_prob hΓ hβ 1
  intro Δ
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have H := ScalarCascade.clone_terminal_full_mass_one (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*T) y Δ
  rw [show β^2*T-(Δ:ℝ)=β^2*q from by change β^2*T-β^2*(T-q)=β^2*q; ring] at H
  exact H

end SK
end
end
#print axioms SK.ScalarCascade.clone_terminal_full_mass_one
#print axioms SK.clone_original_terminal_actual_mass_one
