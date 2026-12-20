module
public import SKCloneGroupTreeRegular
public import SKCloneActualTerminalControl
public import SKCloneDynamicApproximation
public import SKCloneRestrictedPressure

/- BEGIN EXACT SOURCE SKCloneGroupTerminalMarkStable.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {P I J : Type} [MeasurableSpace P] [Fintype I] [Fintype J]
  {μ : Measure P} [IsProbabilityMeasure μ] {Γ β : ℝ}

private theorem clone_expo_log_delta_upper {F G : P→ℝ} (hF : Tame F) (hG : Tame G)
    {C : ℝ} (h : ∀ p,F p≤G p+C) :
    Real.log (expoZ μ F)-Real.log (expoZ μ G)≤C := by
  have eq : Real.exp C*expoZ μ G =∫ p,Real.exp C*Real.exp (G p) ∂μ := by
    rw [expoZ,integral_const_mul]
  have e : expoZ μ F≤Real.exp C*expoZ μ G := by
    rw [eq]
    exact integral_mono (tame_int (tame_exp hF))
      ((tame_int (tame_exp hG)).const_mul _) (fun p=>by rw [← Real.exp_add,add_comm C];exact Real.exp_le_exp.mpr (h p))
  have he := Real.log_le_log (expo_pos hF) e
  rw [Real.log_mul (Real.exp_pos _).ne' (expo_pos hG).ne',Real.log_exp] at he
  linarith only [he]

/-- Uniform true terminal log sensitivity to the diagonal mark.
It holds with the actual original coupled test kept unchanged. -/
theorem clone_group_mark_log_stable (hΓ : 0≤Γ) (hβ : 0<β) (X Y : Kern)
    (T θ : ℝ) {B : (I→History 1)→ℝ} (hB : Tame B) (y : I→ℝ) :
    |cloneActualTerminalLog Γ β X T θ B y-cloneActualTerminalLog Γ β Y T θ B y|≤
      (Fintype.card I:ℝ)*‖X-Y‖ := by
  have := free_prob hΓ hβ 1
  let μ := Measure.pi (fun _ : I=>freeLoops 1 Γ β)
  have : IsProbabilityMeasure μ := by dsimp [μ];infer_instance
  let F (X : Kern) := fun p=>cloneActualTerminalScore β X T y p+θ*B p
  have hF (X : Kern) : Tame (F X) :=
    tame_add (clone_actual_terminal_score_tame β X T y) (tame_mul (tame_const θ) hB)
  let C := (Fintype.card I:ℝ)*‖X-Y‖
  have e (p : I→History 1) :
      F X p-F Y p=∑ i,inner ℝ (X-Y) (Qblock β (p i)) := by
    simp only [F,cloneActualTerminalScore,ScalarCascade.cloneTerminalAction,localMark,
      Nat.cast_one,one_mul,inner_sub_left]
    have cancel (a b c : ℝ) : a+c-(b+c)=a-b := by ring
    rw [cancel,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have h (p : I→History 1) : |F X p-F Y p|≤C := by
    rw [e]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : I,‖X-Y‖ := Finset.sum_le_sum (fun i _=>
        (abs_real_inner_le_norm _ _).trans (by
          simpa only [Qblock,mul_one] using mul_le_mul_of_nonneg_left
            (cross_unit β (p i) (p i)) (norm_nonneg (X-Y))))
      _ = _ := by simp [C]
  change |Real.log (expoZ μ (F X))-Real.log (expoZ μ (F Y))|≤C
  refine abs_le.mpr ⟨?_,clone_expo_log_delta_upper (hF X) (hF Y) (fun p=>by linarith only [(abs_le.mp (h p)).2])⟩
  have he := clone_expo_log_delta_upper (μ:=μ) (hF Y) (hF X) (C:=C)
    (fun p=>by linarith only [(abs_le.mp (h p)).1])
  linarith only [he]

end SK
end
end
#print axioms SK.clone_group_mark_log_stable

/- END EXACT SOURCE SKCloneGroupTerminalMarkStable.lean -/

/- BEGIN EXACT SOURCE SKCloneProjectedGroupWindow.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β : ℝ}

set_option linter.unusedSectionVars false in
/-- Retarget the literal original joint overlap window by a
uniform strong diagonal error; the mixed test never changes. -/
theorem clone_group_window_shift {D₀ D₁ : R×R→Kern} {ε δ : ℝ}
    (h : ∀ a b,‖D₀ (a,b)-D₁ (a,b)‖≤δ) :
    cloneExactGroupWindow (n:=n) β D₀ ε⊆cloneExactGroupWindow β D₁ (ε+δ) := by
  intro p hp ab
  have e := dist_triangle (cloneCrossBlocks β p p ab) (D₀ ab) (D₁ ab)
  simp only [dist_eq_norm] at e
  exact e.trans_lt (add_lt_add_of_lt_of_le (hp ab) (h ab.1 ab.2))

theorem clone_group_diagonal_center_shift (P ρ ρ' : Kern) (s : ℝ)
    {δ : ℝ} (hδ : 0≤δ) (h : ‖ρ-ρ'‖≤δ) :
    ∀ a b,‖cloneGroupTerminal d P ρ s (a,b)-cloneGroupTerminal d P ρ' s (a,b)‖≤δ := by
  intro a b
  by_cases e : a=b
  · simpa only [cloneGroupTerminal,e,if_true] using h
  · simp only [cloneGroupTerminal,e,if_false,sub_self,norm_zero]
    exact hδ

/-- Original constrained expected logs are monotone under a true
physical-window inclusion. Positive-prior parts use precisely the
same normalization and never identify two different conditional laws. -/
theorem clone_restricted_pressure_window_le (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    {D₀ D₁ : R×R→Kern} {ε₀ ε₁ θ : ℝ} (r : W→R)
    (h : cloneExactGroupWindow (n:=n) β D₀ ε₀⊆cloneExactGroupWindow β D₁ ε₁)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₀ ε₀)≠0) (g : Sample n) :
    cloneRestrictedSamplePressure Γ β θ D₀ ε₀ r g≤
      cloneRestrictedSamplePressure Γ β θ D₁ ε₁ r g := by
  have hp : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₁ ε₁)≠0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le (measure_mono h))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  refine le_of_mul_le_mul_left ?_ hn'
  apply Real.exp_le_exp.mp
  rw [clone_restricted_real_partition hΓ hβ hn D₀ ε₀ θ r hE,
    clone_restricted_real_partition hΓ hβ hn D₁ ε₁ θ r hp]
  let V (p : R→History n) := cloneGroupAction β g p+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p
  have := free_prob hΓ hβ n
  have : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by unfold cloneFreeGroup;infer_instance
  have hA : Tame (cloneGroupAction (R:=R) β g) := by
    apply tame_sum
    intro a
    change Tame (fun p : R→History n=>∑ e,siteLoad β e (p a)*g e)
    exact tame_sum (fun e=>tame_mul (pair_tame (f:=siteLoad β e) (r:=fun p : R→History n=>p a)
      (site_tame β e) (measurable_pi_apply a)) (tame_const (g e)))
  have ht : Tame (clone_original_actual_empirical_moment (n:=n) β r) :=
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩
  change (∫ p in cloneExactGroupWindow β D₀ ε₀,Real.exp (V p) ∂cloneFreeGroup n R Γ β) ≤_
  have hi : Integrable (fun p=>Real.exp (V p)) (cloneFreeGroup n R Γ β) :=
    tame_int (tame_exp (tame_add hA (tame_mul (tame_const _) ht)))
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _=>(Real.exp_pos _).le) (ae_of_all _ h)

end SK
end
end
#print axioms SK.clone_group_diagonal_center_shift
#print axioms SK.clone_restricted_pressure_window_le

/- END EXACT SOURCE SKCloneProjectedGroupWindow.lean -/
