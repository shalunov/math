module
public import SKCloneMarkedReflectedLimit
public import SKCloneActualDualRadius
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace
namespace SK
set_option maxHeartbeats 800000

theorem r102_actual_marked_retained_scalar_symmetry {Γ β τ : ℝ} {K : Kern} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ τ K (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ a b : ℕ,cloneRetainedScalar hβ x a b =
      cloneRetainedScalar hβ x b a := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  let F : Set CloneRetained := {x | cloneRetainedScalar hβ x a b=cloneRetainedScalar hβ x b a}
  have hF : IsClosed F := isClosed_eq (clone_retained_scalar_cont hβ a b) (clone_retained_scalar_cont hβ b a)
  have hμ (m : ℕ) : (cloneRetainedLaw hΓ hβ τ K (i m) : Measure CloneRetained) F=1 := by
    change (((cloneOriginalInfiniteKernel hΓ hβ τ K) ∘ₘ disorder (N m)).map
      (cloneRetainedActual β (i m))) F=1
    rw [Measure.map_apply (clone_retained_actual_meas β (i m)) hF.measurableSet]
    have e : cloneRetainedActual β (i m) ⁻¹' F=Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      change inner ℝ (probeMark hβ 0) (Rblock β (p a) (p b)) =
        inner ℝ (probeMark hβ 0) (Rblock β (p b) (p a))
      rw [static_project hβ,static_project hβ,static_formula,static_formula]
      congr 1
      exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
    rw [e,measure_univ]
  have e := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF
  simp_rw [hμ] at e
  rw [limsup_const] at e
  exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr (le_antisymm prob_le_one e)

theorem r102_actual_marked_two_label_midpoint {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ a K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x))
    {j l : ℕ} (hjl : j≠l) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      2*cloneRetainedScalar hβ x j l≤H x j (β/2)+H x l (β/2) := by
  let r₀ : Fin 2 ↪ ℕ := ⟨![j,l],by
    intro c d h
    fin_cases c <;> fin_cases d <;> simp_all⟩
  let u (_ : Fin 2) := β/4
  let b : Fin 2→ℝ := ![1,-1]
  have hu (_ : Fin 2) : β/4∈Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith [hβ.le]⟩
  have hs : β/4∈Icc (0:ℝ) β := ⟨(hu 0).1,by linarith [hβ.le]⟩
  have ht : β-β/4∈Icc (0:ℝ) β := ⟨by linarith [hβ.le],by linarith [hs.1]⟩
  have he : |β/4-(β-β/4)|=β/2 := by
    rw [abs_of_nonpos (by linarith [hβ.le])]
    ring
  filter_upwards [r102_actual_marked_retained_conditional_reflection hΓ hβ hRP N hN i hρ H hClock
      u hu r₀ id b,hClock,r102_retained_marked_norm hΓ hβ N i hρ,
      r102_actual_marked_retained_scalar_symmetry hΓ hβ N i hρ] with x hx hz hnorm hsym
  have hread (c d : Fin 2) :
      cloneRetainedReflectVals β u r₀ id x (.cross,(c,d)) =
        if r₀ c=r₀ d then H x (r₀ c) (β/2) else cloneRetainedScalar hβ x (r₀ c) (r₀ d) := by
    simp only [cloneRetainedReflectVals,cloneReflectLabels,cloneReflectedPin, u,id_eq]
    rw [r102_marked_clock_physical_pin hβ hz hnorm _ _ hs ht,he]
    rfl
  change 0≤∑ c : Fin 2,∑ d : Fin 2,b c*b d*cloneRetainedReflectVals β u r₀ id x (.cross,(c,d)) at hx
  simp_rw [hread] at hx
  have r0 : r₀ 0=j := rfl
  have r1 : r₀ 1=l := rfl
  simp [Fin.sum_univ_two,b,r0,r1] at hx
  linarith only [hx,hsym j l]

/-- A point of the *actual two-label scalar law's* support lies below
the common physical midpoint. Equality of the two marked diagonal
profiles is an explicit physical phase attachment, not inferred from
equal marginal distributions. -/
theorem r102_actual_marked_supported_top_le_midpoint {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ a K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ) (H₀ : ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x))
    {j l : ℕ} (hjl : j≠l)
    (hSame : ∀ᵐ x ∂(ρ : Measure CloneRetained),H x j (β/2)=H₀ (β/2) ∧ H x l (β/2)=H₀ (β/2))
    {q : ℝ} (hq : q∈((ρ : Measure CloneRetained).map (fun x=>cloneRetainedScalar hβ x j l)).support) :
    q≤H₀ (β/2) := by
  have ha : ∀ᵐ x ∂(ρ : Measure CloneRetained),cloneRetainedScalar hβ x j l≤H₀ (β/2) := by
    filter_upwards [r102_actual_marked_two_label_midpoint hΓ hβ hRP N hN i hρ H hClock hjl,hSame]
      with x hx hE
    linarith only [hx,hE.1,hE.2]
  by_contra! hBad
  have hd := (Measure.mem_support_iff_forall q).mp hq _ (Ioi_mem_nhds hBad)
  rw [Measure.map_apply (clone_retained_scalar_cont hβ j l).measurable measurableSet_Ioi] at hd
  have hz : (ρ : Measure CloneRetained)
      ((fun x=>cloneRetainedScalar hβ x j l) ⁻¹' Ioi (H₀ (β/2)))=0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact ha.mono (fun _ hx=>not_lt.mpr hx)
  exact (ne_of_gt hd) hz

end SK
end
end
#print axioms SK.r102_actual_marked_retained_scalar_symmetry
#print axioms SK.r102_actual_marked_two_label_midpoint
#print axioms SK.r102_actual_marked_supported_top_le_midpoint
