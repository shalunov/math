module
public import SKCloneTerminalFullLaw
public import SKClonePowerRecursion

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I : Type} [Fintype I] {Γ β : ℝ}

def cloneActualTerminalScore (β : ℝ) (X : Kern) (T : ℝ) (y : I→ℝ) (p : I→History 1) : ℝ :=
  ∑ a,ScalarCascade.cloneTerminalAction (timeMean β (0:Fin 1))
    (localMark β X) (β^2*T) (y a) (p a)

def cloneActualTerminalLog (Γ β : ℝ) (X : Kern) (T θ : ℝ) (B : (I→History 1)→ℝ)
    (y : I→ℝ) : ℝ :=
  Real.log (∫ p,Real.exp (cloneActualTerminalScore β X T y p+θ*B p)
    ∂Measure.pi (fun _ : I=>freeLoops 1 Γ β))

theorem clone_actual_single_terminal_tame (β : ℝ) (X : Kern) (T y : ℝ) :
    Tame (ScalarCascade.cloneTerminalAction (timeMean β (0:Fin 1))
      (localMark β X) (β^2*T) y) := by
  let m := timeMean β (0:Fin 1)
  let a : History 1→ℝ := localMark β X
  have hm := mean_tame β (0:Fin 1)
  have ha := local_tilt_tame β X 1
  let c := -(β^2*T/2)
  convert tame_add (tame_add (tame_mul (tame_const y) hm) ha)
    (tame_mul (tame_const c) (tame_mul hm hm)) using 1
  funext p
  unfold ScalarCascade.cloneTerminalAction c
  ring

theorem clone_actual_terminal_score_tame (β : ℝ) (X : Kern) (T : ℝ) (y : I→ℝ) :
    Tame (cloneActualTerminalScore β X T y) := by
  unfold cloneActualTerminalScore
  apply tame_sum
  intro a
  exact pair_tame (clone_actual_single_terminal_tame β X T (y a)) (measurable_pi_apply a)

theorem clone_actual_terminal_log_zero (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (T : ℝ) (B : (I→History 1)→ℝ) (y : I→ℝ) :
    cloneActualTerminalLog Γ β X T 0 B y =
      ∑ i,printedScalarTerminal Γ β X T (y i) := by
  have := free_prob hΓ hβ 1
  unfold cloneActualTerminalLog cloneActualTerminalScore
  simp only [zero_mul,add_zero,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i p=>Real.exp
    (ScalarCascade.cloneTerminalAction (timeMean β (0:Fin 1)) (localMark β X) (β^2*T) (y i) p))]
  unfold printedScalarTerminal ScalarCascade.terminalValue ScalarCascade.terminalMass
  apply Real.log_prod
  intro i _
  exact (expo_pos (clone_actual_single_terminal_tame β X T (y i))).ne'

/-- Perturbing the exact physical terminal group score and keeping
the real zero-tested normalizer gives the moment-generating
function under the normal product of the original loop laws. -/
theorem clone_actual_terminal_test_ratio (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (T θ : ℝ) {B : (I→History 1)→ℝ} (hB : Tame B) (y : I→ℝ) :
    Real.exp (cloneActualTerminalLog Γ β X T θ B y-cloneActualTerminalLog Γ β X T 0 B y) =
      ∫ p,Real.exp (θ*B p) ∂Measure.pi (fun a=>cloneOriginalTerminalKernel hΓ hβ X T (y a)) := by
  have := free_prob hΓ hβ 1
  let f (a : I) := ScalarCascade.cloneTerminalAction (timeMean β (0:Fin 1))
    (localMark β X) (β^2*T) (y a)
  let μ := freeLoops 1 Γ β
  have hf (a : I) : Measurable (f a) := (clone_actual_single_terminal_tame β X T (y a)).1
  have hint (a : I) : Integrable (fun p=>Real.exp (f a p)) μ :=
    by simpa using expo_int (μ:=μ) (clone_actual_single_terminal_tame β X T (y a)) (tame_const (1:ℝ))
  change _ = ∫ p,Real.exp (θ*B p) ∂Measure.pi (fun a=>μ.tilted (f a))
  rw [← clone_split_normalized_tilt f hf hint,integral_exp_tilted]
  have hF := clone_actual_terminal_score_tame β X T y
  have hpos := expo_pos (μ:=Measure.pi (fun _ : I=>μ)) hF
  have hg := expo_pos (μ:=Measure.pi (fun _ : I=>μ)) (tame_add hF (tame_mul (tame_const θ) hB))
  change 0<(∫ p,Real.exp (cloneActualTerminalScore β X T y p) ∂Measure.pi (fun _ : I=>μ)) at hpos
  change 0<(∫ p,Real.exp (cloneActualTerminalScore β X T y p+θ*B p) ∂Measure.pi (fun _ : I=>μ)) at hg
  unfold cloneActualTerminalLog
  dsimp only [μ] at hg hpos
  simp only [zero_mul,add_zero,Real.exp_sub]
  rw [Real.exp_log hg,Real.exp_log hpos]
  rfl

theorem clone_actual_terminal_test_bound (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (T θ : ℝ) {B : (I→History 1)→ℝ} (hB : Measurable B) (hcap : ∀ p,|B p|≤1) (y : I→ℝ) :
    cloneActualTerminalLog Γ β X T θ B y ≤
      (∑ a,printedScalarTerminal Γ β X T (y a))+
        θ*(∫ p,B p ∂Measure.pi (fun a=>cloneOriginalTerminalKernel hΓ hβ X T (y a)))+θ^2/2 := by
  let μ := Measure.pi (fun a=>cloneOriginalTerminalKernel hΓ hβ X T (y a))
  have (a : I) : IsProbabilityMeasure (cloneOriginalTerminalKernel hΓ hβ X T (y a)) := inferInstance
  have : IsProbabilityMeasure μ := inferInstance
  have h := clone_test_hoeffding (μ:=μ) hB.aemeasurable
    (ae_of_all _ fun p=>(abs_le.mp (hcap p))) θ
  rw [← clone_actual_terminal_test_ratio hΓ hβ X T θ ⟨hB,1,hcap⟩ y] at h
  have h' := Real.exp_le_exp.mp h
  rw [clone_actual_terminal_log_zero hΓ hβ X T B y] at h'
  unfold μ at h'
  linarith only [h']
end SK
end
end
#print axioms SK.clone_actual_terminal_test_ratio
#print axioms SK.clone_actual_terminal_test_bound
