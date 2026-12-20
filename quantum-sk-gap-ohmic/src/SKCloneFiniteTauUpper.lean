module
public import SKCloneFullFiniteField

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n m d : ℕ} {I J W : Type} [Fintype I] [Fintype J] [Fintype W]

theorem clone_physical_leg_tame (β : ℝ) (v : ClockVector) (j : Fin n) :
    Tame (fun p : History n=>∫ t,oneLeg β p j v t ∂clock) := by
  refine ⟨?_,∫ t,|v t| ∂clock,fun p=>?_⟩
  · have h : Measurable (fun z : History n×ℝ=>oneLeg β z.1 j v z.2) :=
      (Lp.stronglyMeasurable v).measurable.comp measurable_snd |>.mul
        ((spin_joint n j).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    exact h.stronglyMeasurable.integral_prod_right.measurable
  · rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((Lp.memLp v).integrable (by norm_num)).abs
    filter_upwards with t
    simp [oneLeg,Real.norm_eq_abs,abs_spin]

theorem clone_projected_leg_tame (β : ℝ) (u : I→ClockVector) (B : Matrix I I ℝ)
    (i : Fin n) (c : I) : Tame (fun p=>cloneProjectedLeg β u B p i c) :=
  tame_sum fun j=>tame_mul (tame_const (B c j)) (clone_physical_leg_tame β (u j) i)

set_option linter.unusedSectionVars false in
theorem clone_all_static_field_tame (β : ℝ) (Z : I→Fin m→ℝ) (W : J→Fin m→ℝ)
    (e : (Fin n×I) ⊕ (Fin d×(Fin n×J))) :
    Tame (cloneStaticField (R:=Fin d) β Z W e) := by
  rcases e with e|e
  · change Tame (fun x : (Fin d→History n)×Fin m=>∑ a : Fin d,siteTree β Z e (x.1 a,x.2))
    apply tame_sum
    intro a
    exact pair_tame (r:=fun x : (Fin d→History n)×Fin m=>(x.1 a,x.2)) (site_tree_tame β Z e)
      (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  · change Tame (fun x : (Fin d→History n)×Fin m=>siteTree β W e.2 (x.1 e.1,x.2))
    exact pair_tame (r:=fun x : (Fin d→History n)×Fin m=>(x.1 e.1,x.2)) (site_tree_tame β W e.2)
      (((measurable_pi_apply e.1).comp measurable_fst).prodMk measurable_snd)

theorem clone_all_dynamic_field_tame (β : ℝ) (u : I→ClockVector) (B : Matrix I I ℝ)
    (c : LeafCode m) (k : ℕ) (j : Fin d × (Finset (Fin m) × (Fin n × I))) :
    Tame (cloneDynamicField β u B c k j) := by
  have h₁ := pair_tame (finite_tame (fun l:Fin m=>if leafCut c l (k+1)=j.2.1 then β else 0))
    (r:=fun p : (Fin d→History n)×Fin m=>p.2) measurable_snd
  have h₂ := pair_tame (clone_projected_leg_tame β u B j.2.2.1 j.2.2.2)
    (r:=fun p : (Fin d→History n)×Fin m=>p.1 j.1)
    ((measurable_pi_apply j.1).comp measurable_fst)
  have he : cloneDynamicField β u B c k j =
      (fun p : (Fin d→History n)×Fin m=>
        (if leafCut c p.2 (k+1)=j.2.1 then β else 0) *
          cloneProjectedLeg β u B (p.1 j.1) j.2.2.1 j.2.2.2) := by
    funext p
    by_cases h : leafCut c p.2 (k+1)=j.2.1 <;> simp [cloneDynamicField,h]
  rw [he]
  exact tame_mul h₁ h₂

/-- The finite projected marked group comparison with all Gaussian
    coefficients realized from the physical clock residual and the
    finite leaf tree. The test is still the actual normalized
    finite original same-site empirical monomial on the Hilbert ball;
    no covariance/pressure/moment premises disguise the comparison. -/
theorem clone_finite_tau_group_upper {Γ β s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : 0≤s) (hε : 0≤ε) (hn : 0<n)
    (k : ℕ) (c : LeafCode m) (t : ℕ→ℝ) (ht : t 0=0) (hm : Monotone t)
    (hT : s≤t k) (hL : t (k+1)=t k)
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A)
    (r : W→Fin d) (ν : Measure (Fin m)) [IsProbabilityMeasure ν]
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0)
        (cloneFiniteTerminalCenter hβ (t k) u A) s) ε)≠0) :
    ∃ B : Matrix I I ℝ, (∀ i j, (∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j) ∧
    let ρ := cloneFiniteTerminalCenter hβ (t k) u A
    let D₀ := cloneGroupTerminal d (probeMark hβ 0) ρ s
    let Gfun := Sum.elim (cloneStaticField (n:=n) (R:=Fin d) β
      (trialLoad k c (fun j=>β^2*min s (t j))) (trialLoad k c (fun j=>β^2*(t j-min s (t j)))))
      (cloneDynamicField β u B c k)
    let Y := trialLoad k c (cloneCompProfile n d k β s (probeMark hβ 0) ρ t)
    let μ := (cloneExactGroupPrior (n:=n) Γ β D₀ ε).prod ν
    let b := fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin m=>
      (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1.1
    cloneRawValue μ b (cloneActualGroupLoad β (fun p=>p.1.1) Prod.snd Y) ≤
      cloneRawValue μ b (fun j p=>Gfun j (p.1.1,p.2)) + (n:ℝ)*β^2*(Fintype.card (Fin d):ℝ)^2*ε^2/4 := by
  obtain ⟨B,hB⟩ := clone_dynamic_clock_factor u hA
  refine ⟨B,hB,?_⟩
  intro ρ D₀ Gfun Y μ b
  let D := fun l l'=>if trialDepth k c l l'≤k then
        cloneGroupPath d (probeMark hβ 0) s (t (trialDepth k c l l')) else D₀
  have hNorm := clone_finite_center_norm hβ u hA (T:=t k)
  have hc := clone_original_compensation_realized n d k m β s (probeMark hβ 0) ρ t ht hs
    (clone_static_probe_unit hβ) hT hNorm hm c
  have hmeas : Measurable (fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin m=>(p.1.1,p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have htame j : Tame (fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin m=>Gfun j (p.1.1,p.2)) := by
    rcases j with j|j
    · exact pair_tame (clone_all_static_field_tame β _ _ j) hmeas
    · exact pair_tame (clone_all_dynamic_field_tame β u B c k j) hmeas
  exact clone_actual_group_test_upper hΓ hβ hn r D₀ ε θ hε hE ν D
    (clone_original_compensation_true_diag d k m s (probeMark hβ 0) ρ t c)
    Y (fun j p=>Gfun j (p.1.1,p.2)) htame hc
    (fun x y=>clone_original_finite_full_field hn hβ hs k c t ht hm hT hL u B A hB
      (x.1.1,x.2) (y.1.1,y.2))

end SK
end
end
#print axioms SK.clone_finite_tau_group_upper
