module
public import SKClonePinIdentification
public import SKCloneRetainedReflectionLower
public import SKCloneReflectionWitnessAssemble
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option maxHeartbeats 600000

variable {I R : Type} [Fintype I] [Fintype R]

def cloneRetainedReflectVals (β : ℝ) (u : I→ℝ) (r₀ : R ↪ ℕ) (r : I→R)
    (x : CloneRetained) (j : CloneReflectLeg I) : ℝ :=
  cloneRetainedPhysicalPin β (cloneReflectedPin β u r j).1 (cloneReflectedPin β u r j).2
    (x.1 (cloneReflectLabels r₀ r j))

set_option linter.unusedSectionVars false in
theorem clone_retained_reflect_vals_meas (β : ℝ) (u : I→ℝ) (r₀ : R ↪ ℕ) (r : I→R) :
    Measurable (cloneRetainedReflectVals β u r₀ r) :=
  measurable_pi_lambda _ fun j=>
    (clone_retained_physical_pin_meas _ _ _).comp
      ((continuous_apply (cloneReflectLabels r₀ r j)).comp
        (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).measurable

set_option linter.unusedSectionVars false in
theorem clone_retained_reflect_vals_cap (β : ℝ) (u : I→ℝ) (r₀ : R ↪ ℕ) (r : I→R)
    (x : CloneRetained) (j : CloneReflectLeg I) :
    |cloneRetainedReflectVals β u r₀ r x j|≤1 := clone_clip_abs _

theorem clone_actual_retained_reflect_window_tendsto {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      Tendsto (fun m=>cloneWindowRetainedVector (cloneReflectWindowMark β (clonePinWidth m) u r)
        (cloneReflectLabels r₀ r) x) atTop (𝓝 (cloneRetainedReflectVals β u r₀ r x)) := by
  have he : ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ j : CloneReflectLeg I,
      Tendsto (fun m=>cloneWindowRetainedVector (cloneReflectWindowMark β (clonePinWidth m) u r)
        (cloneReflectLabels r₀ r) x j) atTop (𝓝 (cloneRetainedReflectVals β u r₀ r x j)) := by
    apply ae_all_iff.mpr
    intro j
    let a := r₀ (r j.2.1)
    let b := r₀ (r j.2.2)
    let s := (cloneReflectedPin β u r j).1/β
    let t := (cloneReflectedPin β u r j).2/β
    have hst := clone_reflected_pin_clock hβ.le hu r j
    have hs : s∈Icc (0:ℝ) 1 := clone_reflected_unit_clock hβ hst.1
    have ht : t∈Icc (0:ℝ) 1 := clone_reflected_unit_clock hβ hst.2
    have H : ∀ᵐ x ∂(ρ : Measure CloneRetained),
        Tendsto (fun k=>cloneWindowValue s t k (x.1 (a,b))) atTop
          (𝓝 (cloneRetainedPin s t (x.1 (a,b)))) := by
      by_cases h : a=b
      · rw [← h]
        exact clone_retained_diagonal_pins hΓ hβ N hN i a hρ hs ht
      · exact (clone_retained_offdiag_pins hΓ hβ N hN i hρ h hs ht).mono (fun _ h=>h.1)
    simpa only [cloneWindowValue,cloneWindowRetainedVector,cloneReflectWindowMark,
      cloneRetainedReflectVals,cloneReflectLabels,cloneRetainedPhysicalPin,a,b,s,t] using H
  filter_upwards [he] with x hx
  exact tendsto_pi_nhds.mpr hx

set_option linter.unusedSectionVars false in
theorem clone_physical_three_lags {β : ℝ} (hβ : 0≤β) {u : I→ℝ}
    (hu : ∀ j,u j∈Icc 0 (β/2)) (r : I→R) (j : I×I)
    (h : r j.1=r j.2) :
    ∀ s : CloneReflectSide,
      |(cloneReflectedPin β u r (s,j)).1-(cloneReflectedPin β u r (s,j)).2| =
          |(cloneReflectedPin β u r (.cross,j)).1-(cloneReflectedPin β u r (.cross,j)).2| ∨
      |(cloneReflectedPin β u r (s,j)).1-(cloneReflectedPin β u r (s,j)).2| =
          β-|(cloneReflectedPin β u r (.cross,j)).1-(cloneReflectedPin β u r (.cross,j)).2| := by
  have hSum : u j.1+u j.2≤β := by linarith only [(hu j.1).2,(hu j.2).2]
  have hμ := (clone_fold_clock hβ hu j).1
  have hc : |u j.1-(β-u j.2)|=β-(u j.1+u j.2) := by rw [abs_of_nonpos (by linarith only [hSum])]; ring
  have hm : reflectedFold β (u j.1+u j.2)=|u j.1-(β-u j.2)| ∨
      reflectedFold β (u j.1+u j.2)=β-|u j.1-(β-u j.2)| := by
    rw [hc,reflectedFold]
    by_cases hlt : u j.1+u j.2≤β-(u j.1+u j.2)
    · right; rw [min_eq_left hlt]; ring
    · exact Or.inl (min_eq_right (le_of_not_ge hlt))
  rcases j with ⟨j,k⟩
  intro s
  cases s
  · simpa only [cloneReflectedPin,h,if_true,zero_sub,abs_neg,abs_of_nonneg hμ] using hm
  · simpa only [cloneReflectedPin,h,if_true,sub_sub_cancel,abs_of_nonneg hμ] using hm
  · exact Or.inl rfl

theorem clone_retained_reflection_panel_agrees {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ s : CloneReflectSide,∀ j : I×I,
      cloneRetainedReflectVals β u r₀ r x (s,j) =
        cloneRetainedReflectVals β u r₀ r x (.cross,j) := by
  apply ae_all_iff.mpr
  intro s
  apply ae_all_iff.mpr
  intro j
  let p := cloneReflectedPin β u r (s,j)
  let q := cloneReflectedPin β u r (.cross,j)
  have hp := clone_reflected_pin_clock hβ.le hu r (s,j)
  have hq := clone_reflected_pin_clock hβ.le hu r (.cross,j)
  let a := r₀ (r j.1)
  let b := r₀ (r j.2)
  have H : ∀ᵐ x ∂(ρ : Measure CloneRetained),cloneRetainedPhysicalPin β p.1 p.2 (x.1 (a,b)) =
      cloneRetainedPhysicalPin β q.1 q.2 (x.1 (a,b)) := by
    by_cases h : r j.1=r j.2
    · have hB : a=b := congrArg r₀ h
      rw [← hB]
      exact clone_same_diagonal_folded_pins hΓ hβ N hN i a hρ hp.1 hp.2 hq.1 hq.2
        (clone_physical_three_lags hβ.le hu r j h s)
    · have hB : a≠b := fun hab=>h (r₀.injective hab)
      filter_upwards [clone_retained_offdiag_pins hΓ hβ N hN i hρ hB
          (clone_reflected_unit_clock hβ hp.1) (clone_reflected_unit_clock hβ hp.2),
        clone_retained_offdiag_pins hΓ hβ N hN i hρ hB
          (clone_reflected_unit_clock hβ hq.1) (clone_reflected_unit_clock hβ hq.2)] with x hx hy
      exact hx.2.trans hy.2.symm
  simpa only [cloneRetainedReflectVals,cloneReflectLabels,a,b,p,q] using H

/-- R102 Chapter 4 simultaneous conditional reflection, on the exact
common retained law of original unmarked quantum SK. Arbitrary finite
families may reuse labels and pins and all real coefficients are
allowed. This is a true a.e. statement after physical conditioning,
not just a positive average matrix or a trial law. -/
theorem clone_original_simultaneous_conditional_reflection {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),0≤reflectPanelQuad b
      (fun j=>cloneRetainedReflectVals β u r₀ r x (.cross,j)) := by
  let C := (cloneReflectMass b)^3
  let F (m : ℕ) := cloneReflectRetainedBCF β (clonePinWidth m) u r₀ r b
  let H := cloneRetainedReflectVals β u r₀ r
  let A x := cloneReflectTest b (H x)
  have ht : Tendsto (fun m=>∫ x,F m x ∂(ρ : Measure CloneRetained))
      atTop (𝓝 (∫ x,A x ∂(ρ : Measure CloneRetained))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>C)
    · exact Eventually.of_forall (fun m=>(F m).continuous.measurable.aestronglyMeasurable)
    · exact Eventually.of_forall (fun m=>ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs]
        exact clone_reflect_test_cap b _ (fun _=>clone_clip_abs _)))
    · exact integrable_const _
    · filter_upwards [clone_actual_retained_reflect_window_tendsto hΓ hβ N hN i hρ u hu r₀ r] with x hx
      exact (clone_reflect_test_cont b).continuousAt.tendsto.comp hx
  have hz := (tendsto_nhdsWithin_iff.mp clone_pin_width_tendsto).1
  have hL : Tendsto (fun m=>-(4*clonePinWidth m*cloneReflectWindowCost Γ β*C*
      (Fintype.card (CloneReflectLeg I):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,neg_zero] using
      ((((hz.const_mul 4).mul_const (cloneReflectWindowCost Γ β)).mul_const C).mul_const
        (Fintype.card (CloneReflectLeg I):ℝ)).neg
  have hp : 0≤∫ x,A x ∂(ρ : Measure CloneRetained) :=
    le_of_tendsto_of_tendsto' hL ht (fun m=>
      clone_retained_reflection_window_lower hΓ hβ (clone_pin_width_pos m) N hN i hρ u hu r₀ r b)
  have he := clone_retained_reflection_panel_agrees hΓ hβ N hN i hρ u hu r₀ r
  exact clone_reflect_joint_witness_ae b H (clone_retained_reflect_vals_meas β u r₀ r)
    (clone_retained_reflect_vals_cap β u r₀ r) he hp

end SK
end
end
#print axioms SK.clone_actual_retained_reflect_window_tendsto
#print axioms SK.clone_retained_reflection_panel_agrees
#print axioms SK.clone_original_simultaneous_conditional_reflection
