module
public import SKCloneOriginalMarkedGroupPressure
public import SKCloneFiniteTauUpper

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators RealInnerProductSpace
namespace SK
set_option maxHeartbeats 1500000
variable {n d m ℓ : ℕ} {R I W : Type} [Fintype R] [Fintype I] [Fintype W]

/-- Adding a fixed external local action does not change any of the
group covariance differences, including unequal replica labels. -/
theorem clone_actual_primal_marked_group_test_upper {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W] (r : W→R)
    (K : Kern) (D₀ : R×R→Kern) (ε θ : ℝ) (hε : 0≤ε)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₀ ε)≠0)
    (ν : Measure (Fin ℓ)) [IsProbabilityMeasure ν]
    (D : Fin ℓ→Fin ℓ→R×R→Kern) (hD : ∀ j,D j j=D₀)
    (Y : J→Fin ℓ→ℝ) (G : I→(cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ)→ℝ)
    (hG : ∀ i,Tame (G i))
    (hComp : ∀ x y, (∑ j,Y j x*Y j y) = (n:ℝ)*cloneGroupXi β (D x y))
    (hSite : ∀ x y, cloneGaussianCov G x y =
      (n:ℝ)*β^2* ∑ ab,inner ℝ (D x.2 y.2 ab) (cloneCrossBlocks β x.1.1 y.1.1 ab)) :
    let μ := (cloneExactGroupPrior (n:=n) Γ β D₀ ε).prod ν
    let b := fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ=>
      clonePrimalMarkedRestrictedTest β θ K D₀ ε r p.1
    cloneRawValue μ b (cloneActualGroupLoad β (fun p=>p.1.1) Prod.snd Y) ≤
      cloneRawValue μ b G + (n:ℝ)*β^2*(Fintype.card R:ℝ)^2*ε^2/4 := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D₀ ε hE
  intro μ b
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hsp : Measurable (fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ=>p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  refine clone_original_constrained_gaussian (μ:=μ) hn β ε hε D (fun p=>p.1.1) Prod.snd Y G b
    hsp (fun j=>pair_tame (finite_tame (Y j)) measurable_snd) hG ?_ (fun x y=>hComp x.2 y.2) hSite ?_
  · exact pair_tame (clone_primal_marked_restricted_test_tame hn β θ K D₀ ε r) measurable_fst
  · intro x ab
    rw [hD]
    exact (x.1.property ab).le

/-- Exact positive-mark group interpolation on the same physical block
window. The mark is carried in the bounded fixed test at both ends. -/
theorem clone_primal_marked_finite_tau_group_upper {Γ β s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : 0≤s) (hε : 0≤ε) (hn : 0<n) (K : Kern)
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
      clonePrimalMarkedRestrictedTest β θ K D₀ ε r p.1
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
  exact clone_actual_primal_marked_group_test_upper hΓ hβ hn r K D₀ ε θ hε hE ν D
    (clone_original_compensation_true_diag d k m s (probeMark hβ 0) ρ t c)
    Y (fun j p=>Gfun j (p.1.1,p.2)) htame hc
    (fun x y=>clone_original_finite_full_field hn hβ hs k c t ht hm hT hL u B A hB
      (x.1.1,x.2) (y.1.1,y.2))

end SK
end
end
#print axioms SK.clone_actual_primal_marked_group_test_upper
#print axioms SK.clone_primal_marked_finite_tau_group_upper
