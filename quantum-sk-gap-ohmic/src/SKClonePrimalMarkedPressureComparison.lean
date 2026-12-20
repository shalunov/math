module
public import SKCloneOriginalMarkedGroupPressure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK
variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β : ℝ}

set_option maxHeartbeats 1000000 in
theorem clone_primal_marked_restricted_sample_ltwo (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    MemLp (clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r) 2 (disorder n) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  have hl := clone_log_ltwo (μ:=cloneExactGroupPrior (n:=n) Γ β D ε)
    (clone_primal_marked_restricted_test_tame hn β θ K D ε r) (clone_restricted_load_tame (n:=n) β D ε)
  let c := Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal)
  have hLog : MemLp (gLog (cloneExactGroupPrior (n:=n) Γ β D ε)
      (clonePrimalMarkedRestrictedTest β θ K D ε r) (cloneRestrictedLoad β D ε) 1 0) 2 (disorder n) := hl
  have q := (memLp_const c : MemLp (fun _ : Sample n=>c) 2 (disorder n)).add hLog
  have eq : clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r =
      fun g=>(c+gLog (cloneExactGroupPrior Γ β D ε)
        (clonePrimalMarkedRestrictedTest β θ K D ε r) (cloneRestrictedLoad β D ε) 1 0 g)*(n:ℝ)⁻¹ := by
    funext g
    rw [clonePrimalMarkedRestrictedPressure,div_eq_mul_inv]
  rw [eq]
  exact q.mul_const ((n:ℝ)⁻¹)

theorem clone_primal_marked_restricted_pressure_edge (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    EdgeBound (clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r)
      ((Fintype.card R:ℝ)*(β/Real.sqrt (2*n))/(n:ℝ)) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  intro x y e he
  unfold clonePrimalMarkedRestrictedPressure
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (show (0:ℝ)<(n:ℝ) from Nat.cast_pos.mpr hn),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold gLog
  apply log_expo_lip (score_tame (clone_primal_marked_restricted_test_tame hn β θ K D ε r)
    (clone_restricted_load_tame (n:=n) β D ε) 1 0 x)
    (score_tame (clone_primal_marked_restricted_test_tame hn β θ K D ε r)
      (clone_restricted_load_tame (n:=n) β D ε) 1 0 y)
  intro p
  rw [clone_primal_marked_restricted_score,clone_primal_marked_restricted_score,add_sub_add_right_eq_sub]
  unfold clonePrimalMarkedGroupAction
  rw [add_sub_add_right_eq_sub]
  exact clone_restricted_group_action_edge hβ x y e he p.1

/-- True restricted original d-replica normalized log pressure has
vanishing Gaussian disorder variance, with the physical d²β²/n
bound. No annealed-log substitution or independently sampled disorder. -/
theorem clone_primal_marked_restricted_pressure_variance (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let f := clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r
    (∫ g,(f g-∫ x,f x ∂disorder n)^2 ∂disorder n) ≤
      (Fintype.card R:ℝ)^2*β^2/(n:ℝ) := by
  intro f
  refine (independent_variance (clone_primal_marked_restricted_sample_ltwo hΓ hβ hn K D ε θ r hE)
    (clone_primal_marked_restricted_pressure_edge hΓ hβ hn K D ε θ r hE)).trans_eq ?_
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem clone_primal_marked_restricted_pressure_window_le (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) {D₀ D₁ : R×R→Kern} {ε₀ ε₁ θ : ℝ} (r : W→R)
    (h : cloneExactGroupWindow (n:=n) β D₀ ε₀⊆cloneExactGroupWindow β D₁ ε₁)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₀ ε₀)≠0) (g : Sample n) :
    clonePrimalMarkedRestrictedPressure Γ β θ K D₀ ε₀ r g≤
      clonePrimalMarkedRestrictedPressure Γ β θ K D₁ ε₁ r g := by
  have hp : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₁ ε₁)≠0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le (measure_mono h))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  refine le_of_mul_le_mul_left ?_ hn'
  apply Real.exp_le_exp.mp
  rw [clone_primal_marked_restricted_real_partition hΓ hβ hn K D₀ ε₀ θ r hE,
    clone_primal_marked_restricted_real_partition hΓ hβ hn K D₁ ε₁ θ r hp]
  let V (p : R→History n) := clonePrimalMarkedGroupAction β K g p+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p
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
    tame_int (tame_exp (tame_add (tame_add hA (tame_sum (fun a=>pair_tame (local_tilt_tame β K n)
      (measurable_pi_apply a)))) (tame_mul (tame_const _) ht)))
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _=>(Real.exp_pos _).le) (ae_of_all _ h)


end SK
end
end
#print axioms SK.clone_primal_marked_restricted_pressure_variance
#print axioms SK.clone_primal_marked_restricted_pressure_window_le
