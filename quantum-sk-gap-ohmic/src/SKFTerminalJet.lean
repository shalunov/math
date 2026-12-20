module
public import SKFCellJet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


open ScalarCascade

theorem value_spatial (h : Measurable f) (j : Measurable g) (k : ∀ p, |f p| ≤ 1)
    (e : ∀ p, |g p| ≤ B) (s : ℝ) (l : heatSmooth (terminalValue μ f g s)) :
    Spatial (terminalValue μ f g s) 1 := by
  let M := terminalMoment μ f g s
  let Z := terminalMass μ f g s
  have z (x) : 0 < Z x := terminal_positive h j k e _ _
  have v : deriv (terminalValue μ f g s) = terminalMean μ f g s :=
    funext fun x => (terminal_value_deriv h j k e s x).deriv
  have w := terminal_mean_deriv (μ:=μ) h j k e s
  have y : adjusted (terminalValue μ f g s) 1 = fun x => M 2 x / Z x := by
    funext x
    rw [adjusted,v,(w x).deriv,one_mul,sub_add_cancel]
  have d (x) : HasDerivAt (fun t => M 2 t / Z t)
      ((M 3 x * Z x - M 2 x * M 1 x) / Z x ^ 2) x := by
    have a := terminal_moment_deriv (μ:=μ) h j k e s x 0
    rw [show terminalMoment μ f g s 0 = Z from funext (terminalMoment_zero _)] at a
    exact (terminal_moment_deriv h j k e s x 2).div a (z x).ne'
  refine ⟨l,v.symm ▸ (show Differentiable ℝ (terminalMean μ f g s) from
    fun x => (w x).differentiableAt),?_,fun x => ?_⟩
  · rw [y];exact fun x => (d x).differentiableAt
  rw [y,(d x).deriv,v]
  change |(M 3 x * Z x - M 2 x * M 1 x) / Z x ^ 2 + 1 * (M 1 x / Z x) * (M 2 x / Z x)| ≤ _
  rw [show (M 3 x * Z x - M 2 x * M 1 x) / Z x ^ 2 + 1 * (M 1 x / Z x) * (M 2 x / Z x) =
    M 3 x / Z x by field_simp [(z x).ne'];ring,abs_div,abs_of_pos (z x),div_le_iff₀ (z x)]
  ring_nf
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (terminal_moment_int h j k e s x 3).abs (terminal_param_integrable h j k e s x)
  intro p
  simp only [abs_mul,Real.abs_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (terminal_powers_cap k p 3)

theorem terminal_spatial (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    Spatial (terminalLog Γ β X q) 1 := by
  have := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have s := terminal_smooth hg hb X q
  rw [printed_terminal_eq] at s ⊢
  exact value_spatial (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs _ _) hB _ s

theorem tower_spatial (h : controlledLog C F) (l : unitSlope F) (a : Spatial F d)
    (p : d ∈ Set.Icc (0:ℝ) 1) (b : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (m : Monotone w)
    (r : ℕ → ℝ) (n : ℕ) (u : ∀ i < n, w i ≤ d) :
    Spatial (heatTower w r n F) 0 := by
  induction n generalizing F C d with
  | zero => exact adj_change a p le_rfl p.1
  | succ n ih =>
    exact ih (heat_step_bound h (r n) (b n).1) (heat_unit h l (b n).1 _)
      (spatial_step h l (adj_change a p (b n).1 (u n (by omega))) (b n) (r n))
      (b n) (fun i hi => m hi.le)

-- REPORTS
end SK
end
end
#check SK.value_spatial
#print axioms SK.value_spatial
#check SK.terminal_spatial
#print axioms SK.terminal_spatial
#check SK.tower_spatial
#print axioms SK.tower_spatial
