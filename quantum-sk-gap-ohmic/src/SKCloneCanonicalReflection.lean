module
public import SKCloneCanonicalLag
public import SKCloneOriginalSimultaneousReflection
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace BigOperators
namespace SK

set_option maxHeartbeats 600000

variable {I R : Type} [Fintype I] [Fintype R]

def cloneCanonicalReflectPanel {β : ℝ} (Γ : ℝ) (hβ : 0<β) (r : I→ℕ)
    (u : I→ℝ) (x : CloneRetained) (j : I×I) : ℝ :=
  if r j.1=r j.2 then cloneCanonicalLag Γ hβ (x.1 (r j.1,r j.1)) (u j.1+u j.2)
  else inner ℝ (probeMark hβ 0) (x.1 (r j.1,r j.2))

set_option linter.unusedSectionVars false in
theorem clone_canonical_reflect_panel_cont {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (r : I→ℕ) (x : CloneRetained) (j : I×I) :
    Continuous (fun u : I→ℝ=>cloneCanonicalReflectPanel Γ hβ r u x j) := by
  unfold cloneCanonicalReflectPanel
  split_ifs
  · have h₁ : Continuous (fun u : I→ℝ=>u j.1) := continuous_apply j.1
    have h₂ : Continuous (fun u : I→ℝ=>u j.2) := continuous_apply j.2
    exact (clone_canonical_lag_cont hΓ hβ _).comp (h₁.add h₂)
  · exact continuous_const

theorem clone_canonical_reflect_quad_cont {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (r : I→ℕ) (x : CloneRetained) :
    Continuous (fun p : (I→ℝ)×(I→ℝ)=>reflectPanelQuad p.2 (cloneCanonicalReflectPanel Γ hβ r p.1 x)) := by
  unfold reflectPanelQuad
  exact continuous_finsetSum _ (fun j _=>continuous_finsetSum _ (fun k _=>
    (((continuous_apply j).comp continuous_snd).mul ((continuous_apply k).comp continuous_snd)).mul
      ((clone_canonical_reflect_panel_cont hΓ hβ r x (j,k)).comp continuous_fst)))

set_option linter.unusedSectionVars false in
theorem clone_actual_canonical_reflect_panel_eq {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (r₀ : R ↪ ℕ) (r : I→R) (u : I→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) (β/2)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ j : I×I,
      cloneRetainedReflectVals β u r₀ r x (.cross,j) =
        cloneCanonicalReflectPanel Γ hβ (fun s=>r₀ (r s)) u x j := by
  apply ae_all_iff.mpr
  intro j
  let a := r₀ (r j.1)
  let b := r₀ (r j.2)
  have hs : u j.1∈Icc (0:ℝ) β := ⟨(hu j.1).1,(hu j.1).2.trans (by linarith [hβ.le])⟩
  have hℓ : u j.1+u j.2∈Icc (0:ℝ) β :=
    ⟨add_nonneg (hu j.1).1 (hu j.2).1,by linarith only [(hu j.1).2,(hu j.2).2]⟩
  have ht : β-u j.2∈Icc (0:ℝ) β := ⟨by linarith only [(hu j.2).2,hβ.le],sub_le_self _ (hu j.2).1⟩
  have H : ∀ᵐ x ∂(ρ : Measure CloneRetained),
      cloneRetainedPhysicalPin β (u j.1) (β-u j.2) (x.1 (a,b)) =
        if a=b then cloneCanonicalLag Γ hβ (x.1 (a,a)) (u j.1+u j.2)
        else inner ℝ (probeMark hβ 0) (x.1 (a,b)) := by
    by_cases h : a=b
    · have he := clone_retained_pin_is_canonical_lag hΓ hβ N hN i a hρ hs ht hℓ (Or.inr (by
        rw [abs_of_nonpos (by linarith only [hℓ.2])];ring))
      filter_upwards [he] with x hx
      rw [if_pos h,← h]
      exact hx
    · filter_upwards [clone_retained_offdiag_pins hΓ hβ N hN i hρ h
        (clone_reflected_unit_clock hβ hs) (clone_reflected_unit_clock hβ ht)] with x hx
      rw [if_neg h]
      exact hx.2
  simpa only [cloneCanonicalReflectPanel,cloneRetainedReflectVals,cloneReflectedPin,
    cloneReflectLabels,a,b] using H

theorem clone_actual_canonical_reflect_quad_nonneg {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (r : I→ℕ) (u : I→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) (β/2)) (b : I→ℝ) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),0≤reflectPanelQuad b (cloneCanonicalReflectPanel Γ hβ r u x) := by
  let J := Finset.univ.image r
  let r₀ : (↥J) ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let r' (s : I) : ↥J := ⟨r s,Finset.mem_image_of_mem r (Finset.mem_univ s)⟩
  filter_upwards [clone_original_simultaneous_conditional_reflection hΓ hβ N hN i hρ u hu r₀ r' b,
    clone_actual_canonical_reflect_panel_eq hΓ hβ N hN i hρ r₀ r' u hu] with x hx he
  have he' : (fun j=>cloneRetainedReflectVals β u r₀ r' x (.cross,j)) =
      cloneCanonicalReflectPanel Γ hβ r u x := funext he
  exact he' ▸ hx

/-- The almost-sure event is shared by all finite lists of original
replica labels, all pin times on the half circle (including cuts),
and all real test coefficients, on the exact retained original law.
The continuous diagonal is selected canonically from the same
physical overlap, not by conditioning on a trial pressure minimizer. -/
theorem clone_original_canonical_reflection_all {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      ∀ (m : ℕ) (r : Fin m→ℕ) (u b : Fin m→ℝ), (∀ j,u j∈Icc (0:ℝ) (β/2))→
        0≤reflectPanelQuad b (cloneCanonicalReflectPanel Γ hβ r u x) := by
  have hC : ∀ᵐ x ∂(ρ : Measure CloneRetained),
      ∀ (m : ℕ) (r : Fin m→ℕ) (u : Fin m→Tick β) (z : Fin m→ℚ),
        0≤reflectPanelQuad (fun j=>(z j:ℝ))
          (cloneCanonicalReflectPanel Γ hβ r (fun j=>(u j).val/2) x) := by
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro u
    apply ae_all_iff.mpr
    intro z
    exact clone_actual_canonical_reflect_quad_nonneg hΓ hβ N hN i hρ r (fun j=>(u j).val/2)
      (fun j=>⟨div_nonneg (u j).property.1.1 (by norm_num),
        div_le_div_of_nonneg_right (u j).property.1.2 (by norm_num)⟩) (fun j=>(z j:ℝ))
  filter_upwards [hC] with x hx
  intro m r u b hu
  let v (k : ℕ) (j : Fin m) := lowerTick hβ k (2*u j)
  have h₂ (j : Fin m) : 2*u j∈Icc (0:ℝ) β :=
    ⟨by linarith [(hu j).1],by linarith [(hu j).2]⟩
  have hv : Tendsto (fun k j=>(v k j).val/2) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [v] using (lower_tendsto hβ (h₂ j)).div_const 2
  choose q hq hle hql using fun j=>Real.exists_seq_rat_strictMono_tendsto (b j)
  have hq' : Tendsto (fun k j=>(q j k:ℝ)) atTop (𝓝 b) := tendsto_pi_nhds.mpr hql
  have h := (clone_canonical_reflect_quad_cont hΓ hβ r x).continuousAt.tendsto.comp (hv.prodMk_nhds hq')
  exact ge_of_tendsto' h (fun k=>hx m r (v k) (fun j=>q j k))

end SK
end
end
#print axioms SK.clone_actual_canonical_reflect_panel_eq
#print axioms SK.clone_original_canonical_reflection_all
