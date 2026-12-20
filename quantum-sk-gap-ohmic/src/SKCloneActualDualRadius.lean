module
public import SKCloneCanonicalReflection
public import SKCloneReflectedDualRadius

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace BigOperators
namespace SK

def cloneRetainedScalar {β : ℝ} (hβ : 0<β) (x : CloneRetained) (a b : ℕ) :=
  inner ℝ (probeMark hβ 0) (x.1 (a,b))

theorem clone_retained_scalar_cont {β : ℝ} (hβ : 0<β) (a b : ℕ) :
    Continuous (fun x : CloneRetained=>cloneRetainedScalar hβ x a b) :=
  (continuous_const : Continuous (fun _ : CloneRetained=>probeMark hβ 0)).inner
    ((continuous_apply (a,b)).comp continuous_fst)

theorem clone_original_retained_scalar_symmetry {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ a b : ℕ,cloneRetainedScalar hβ x a b =
      cloneRetainedScalar hβ x b a := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  let F : Set CloneRetained := {x | cloneRetainedScalar hβ x a b=cloneRetainedScalar hβ x b a}
  have hF : IsClosed F := isClosed_eq (clone_retained_scalar_cont hβ a b) (clone_retained_scalar_cont hβ b a)
  have hμ (m : ℕ) : (cloneRetainedLaw hΓ hβ 0 0 (i m) : Measure CloneRetained) F=1 := by
    change (((cloneOriginalInfiniteKernel hΓ hβ 0 0) ∘ₘ disorder (N m)).map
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

theorem clone_original_retained_midpoint_le_one {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ a : ℕ,cloneCanonicalLag Γ hβ (x.1 (a,a)) (β/2)≤1 := by
  apply ae_all_iff.mpr
  intro a
  have h0 : (0:ℝ)∈Icc 0 β := ⟨le_rfl,hβ.le⟩
  have hh : β/2∈Icc (0:ℝ) β := ⟨by positivity,by linarith [hβ.le]⟩
  filter_upwards [clone_retained_pin_is_canonical_lag hΓ hβ N hN i a hρ h0 hh hh
    (Or.inl (by rw [zero_sub,abs_neg,abs_of_nonneg hh.1]))] with x hx
  rw [← hx]
  exact (abs_le.mp (clone_clip_abs _)).2

theorem clone_actual_reflect_arbitrary_labels {β Γ : ℝ} (hβ : 0<β) (x : CloneRetained)
    (h : ∀ (m : ℕ) (r : Fin m→ℕ) (u b : Fin m→ℝ), (∀ j,u j∈Icc (0:ℝ) (β/2))→
      0≤reflectPanelQuad b (cloneCanonicalReflectPanel Γ hβ r u x))
    {I : Type} [Fintype I] (r : I→ℕ) (u b : I→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) (β/2)) :
    0≤reflectPanelQuad b (cloneCanonicalReflectPanel Γ hβ r u x) := by
  let e := Fintype.equivFin I
  have h0 := h (Fintype.card I) (r ∘ e.symm) (u ∘ e.symm) (b ∘ e.symm) (fun j=>hu _)
  unfold reflectPanelQuad at h0 ⊢
  have E (j k : I) : cloneCanonicalReflectPanel Γ hβ (r ∘ e.symm) (u ∘ e.symm) x (e j,e k) =
      cloneCanonicalReflectPanel Γ hβ r u x (j,k) := by simp [cloneCanonicalReflectPanel]
  simp_rw [← (Equiv.sum_comp e _)] at h0
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,E] using h0

/-- Real reflected Gram supplies a lower bound for the actual
array's scalar dual radius, for any finite list of distinct
outside labels and every real test of the chosen diagonal. -/
theorem clone_actual_reflected_dual_radius_lower {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ (a d m : ℕ) (r : Fin m ↪ ℕ)
      (_hr : ∀ j,r j≠a) (u b : Fin d→ℝ) (v : Fin m→ℝ),
      (∀ j,u j∈Icc (0:ℝ) (β/2)) →
      (∑ j,b j)^2*(2*(∑ j,v j*cloneRetainedScalar hβ x a (r j))-
        reflectPanelQuad v (fun j=>if j.1=j.2 then 1 else cloneRetainedScalar hβ x (r j.1) (r j.2))) ≤
        reflectPanelQuad b (fun j=>cloneCanonicalLag Γ hβ (x.1 (a,a)) (u j.1+u j.2)) := by
  filter_upwards [clone_original_canonical_reflection_all hΓ hβ N hN i hρ,
    clone_original_retained_scalar_symmetry hΓ hβ N i hρ,
    clone_original_retained_midpoint_le_one hΓ hβ N hN i hρ] with x hp hs hm
  intro a d m r hr u b v hu
  let Q (j : Fin d×Fin d) := cloneCanonicalLag Γ hβ (x.1 (a,a)) (u j.1+u j.2)
  let C (j : Fin m×Fin m) := if j.1=j.2 then cloneCanonicalLag Γ hβ (x.1 (r j.1,r j.1)) (β/2)
    else cloneRetainedScalar hβ x (r j.1) (r j.2)
  let R (j : Fin m) := cloneRetainedScalar hβ x a (r j)
  have hc j : C (j,j)≤1 := by simpa only [C,if_true] using hm (r j)
  have hP (z : Fin d→ℝ) (y : Fin m→ℝ) :
      0≤reflectPanelQuad z Q+2*(∑ j,z j)*(∑ j,y j*R j)+reflectPanelQuad y C := by
    let lab : Fin d⊕Fin m→ℕ := Sum.elim (fun _=>a) r
    let time : Fin d⊕Fin m→ℝ := Sum.elim u (fun _=>β/4)
    let coeff : Fin d⊕Fin m→ℝ := Sum.elim z y
    have htime (j : Fin d⊕Fin m) : time j∈Icc (0:ℝ) (β/2) := by
      cases j with
      | inl j => exact hu j
      | inr _ =>
        change β/4∈Icc (0:ℝ) (β/2)
        exact ⟨by positivity,by linarith [hβ.le]⟩
    have hP := clone_actual_reflect_arbitrary_labels hβ x hp lab time coeff htime
    have h11 (j k : Fin d) : cloneCanonicalReflectPanel Γ hβ lab time x (.inl j,.inl k)=Q (j,k) := by
      simp [cloneCanonicalReflectPanel,lab,time,Q]
    have h12 (j : Fin d) (k : Fin m) : cloneCanonicalReflectPanel Γ hβ lab time x (.inl j,.inr k)=R k := by
      simp [cloneCanonicalReflectPanel,lab,R,cloneRetainedScalar,(hr k).symm]
    have h21 (j : Fin m) (k : Fin d) : cloneCanonicalReflectPanel Γ hβ lab time x (.inr j,.inl k)=R j := by
      have he : cloneCanonicalReflectPanel Γ hβ lab time x (.inr j,.inl k) =
          cloneRetainedScalar hβ x (r j) a := by
        simp [cloneCanonicalReflectPanel,lab,hr j,cloneRetainedScalar]
      exact he.trans (hs (r j) a)
    have h22 (j k : Fin m) : cloneCanonicalReflectPanel Γ hβ lab time x (.inr j,.inr k)=C (j,k) := by
      by_cases e : j=k
      · subst k
        simp [cloneCanonicalReflectPanel,lab,time,C,show β/4+β/4=β/2 by ring]
      · have h : r j≠r k := fun h=>e (r.injective h)
        simp [cloneCanonicalReflectPanel,lab,C,cloneRetainedScalar,e,h]
    unfold reflectPanelQuad at hP ⊢
    simp_rw [Fintype.sum_sum_type] at hP
    simp only [coeff,Sum.elim_inl,Sum.elim_inr,h11,h12,h21,h22,Finset.sum_add_distrib] at hP
    have e₁ : (∑ j,∑ k,z j*y k*R k)=(∑ j,z j)*(∑ k,y k*R k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _=>by ring))
    have e₂ : (∑ j,∑ k,y j*z k*R j)=(∑ j,z j)*(∑ k,y k*R k) := by
      rw [Finset.sum_comm]
      rw [← e₁]
      exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>by ring))
    rw [e₁,e₂] at hP
    linarith only [hP]
  have h := clone_reflected_dual_radius_floor Q C R hc hP b v
  let old (j : Fin m×Fin m) : ℝ := @ite ℝ (j.1=j.2) (Classical.propDecidable _) 1 (C j)
  let f (U : Fin m×Fin m→ℝ) := (∑ j,b j)^2*(2*(∑ j,v j*R j)-reflectPanelQuad v U)
  have hh : f old≤reflectPanelQuad b Q := h
  have he : old=
      fun j=>if j.1=j.2 then (1:ℝ) else cloneRetainedScalar hβ x (r j.1) (r j.2) := by
    funext j
    by_cases e : j.1=j.2 <;> simp [old,C,e]
  exact (congrArg f he).ge.trans hh

end SK
end
end
#print axioms SK.clone_original_retained_scalar_symmetry
#print axioms SK.clone_actual_reflected_dual_radius_lower
