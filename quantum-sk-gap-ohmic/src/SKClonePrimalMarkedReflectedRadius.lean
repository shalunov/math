module
public import SKCloneMarkedMidpointTop
public import SKCloneActualRadiusResidual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

set_option maxHeartbeats 2200000
variable {I : Type} [Fintype I]

def clonePrimalMarkedReflectPanel {β : ℝ} (hb : 0<β) (H : ℕ→ℝ→ℝ) (r : I→ℕ)
    (u : I→ℝ) (x : CloneRetained) (j : I×I) : ℝ :=
  if r j.1=r j.2 then H (r j.1) (u j.1+u j.2)
  else inner ℝ (probeMark hb 0) (x.1 (r j.1,r j.2))

theorem clone_primal_marked_reflect_quad_cont {β : ℝ} (hb : 0<β) (r : I→ℕ)
    (x : CloneRetained) {H : ℕ→ℝ→ℝ} (h : R102MarkedRetainedClock hb x H) :
    Continuous (fun p : (I→ℝ)×(I→ℝ) => reflectPanelQuad p.2
      (clonePrimalMarkedReflectPanel hb H r p.1 x)) := by
  have hp (j : I×I) : Continuous (fun u : I→ℝ => clonePrimalMarkedReflectPanel hb H r u x j) := by
    unfold clonePrimalMarkedReflectPanel
    split_ifs
    · exact (h.continuous _).comp ((continuous_apply _).add (continuous_apply _))
    · exact continuous_const
  unfold reflectPanelQuad
  exact continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun k _ =>
    (((continuous_apply j).comp continuous_snd).mul ((continuous_apply k).comp continuous_snd)).mul
      ((hp (j,k)).comp continuous_fst)))

theorem clone_primal_marked_reflect_quad_nonneg {Γ β : ℝ} {K : Kern}
    (hg : 0≤Γ) (hb : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hb x (H x))
    (r : I→ℕ) (u : I→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) (β/2)) (b : I→ℝ) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      0≤reflectPanelQuad b (clonePrimalMarkedReflectPanel hb (H x) r u x) := by
  let J := Finset.univ.image r
  let r₀ : (↥J) ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let r' (s : I) : ↥J := ⟨r s,Finset.mem_image_of_mem r (Finset.mem_univ s)⟩
  filter_upwards [r102_actual_marked_retained_conditional_reflection hg hb hRP N hN i hρ H hClock u hu r₀ r' b,
    r102_retained_marked_norm hg hb N i hρ,hClock] with x h hn hc
  have e (j : I×I) : cloneRetainedReflectVals β u r₀ r' x (.cross,j) =
      clonePrimalMarkedReflectPanel hb (H x) r u x j := by
    have hs := clone_reflected_pin_clock hb.le hu r' (.cross,j)
    have a := r102_marked_clock_physical_pin hb hc hn (r j.1) (r j.2) hs.1 hs.2
    change cloneRetainedPhysicalPin β (u j.1) (β-u j.2) (x.1 (r j.1,r j.2)) = _ at a
    change cloneRetainedPhysicalPin β (u j.1) (β-u j.2) (x.1 (r j.1,r j.2)) = _
    rw [a,clonePrimalMarkedReflectPanel]
    split_ifs with hD <;> try rfl
    change H x (r j.1) |u j.1-(β-u j.2)| = H x (r j.1) (u j.1+u j.2)
    rw [show |u j.1-(β-u j.2)| = β-(u j.1+u j.2) by
      rw [abs_of_nonpos (by linarith [(hu j.1).2,(hu j.2).2])]; ring]
    exact hc.fold _ _ ⟨add_nonneg (hu j.1).1 (hu j.2).1,by linarith [(hu j.1).2,(hu j.2).2]⟩
  simpa only [e] using h
theorem clone_primal_marked_reflection_all {Γ β : ℝ}
    {K : Kern} (hΓ : 0≤Γ) (hβ : 0<β)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      ∀ (m : ℕ) (r : Fin m→ℕ) (u b : Fin m→ℝ), (∀ j,u j∈Icc (0:ℝ) (β/2))→
        0≤reflectPanelQuad b (clonePrimalMarkedReflectPanel hβ (H x) r u x) := by
  have hC : ∀ᵐ x ∂(ρ : Measure CloneRetained),
      ∀ (m : ℕ) (r : Fin m→ℕ) (u : Fin m→Tick β) (z : Fin m→ℚ),
        0≤reflectPanelQuad (fun j=>(z j:ℝ))
          (clonePrimalMarkedReflectPanel hβ (H x) r (fun j=>(u j).val/2) x) := by
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro u
    apply ae_all_iff.mpr
    intro z
    exact clone_primal_marked_reflect_quad_nonneg hΓ hβ hRP N hN i hρ H hClock r (fun j=>(u j).val/2)
      (fun j=>⟨div_nonneg (u j).property.1.1 (by norm_num),
        div_le_div_of_nonneg_right (u j).property.1.2 (by norm_num)⟩) (fun j=>(z j:ℝ))
  filter_upwards [hC,hClock] with x hx hCk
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
  have h := (clone_primal_marked_reflect_quad_cont hβ r x hCk).continuousAt.tendsto.comp (hv.prodMk_nhds hq')
  exact ge_of_tendsto' h (fun k=>hx m r (v k) (fun j=>q j k))

theorem clone_primal_marked_reflect_arbitrary_labels {β : ℝ} (hβ : 0<β) (x : CloneRetained) (H : ℕ→ℝ→ℝ)
    (h : ∀ (m : ℕ) (r : Fin m→ℕ) (u b : Fin m→ℝ), (∀ j,u j∈Icc (0:ℝ) (β/2))→
      0≤reflectPanelQuad b (clonePrimalMarkedReflectPanel hβ H r u x))
    {I : Type} [Fintype I] (r : I→ℕ) (u b : I→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) (β/2)) :
    0≤reflectPanelQuad b (clonePrimalMarkedReflectPanel hβ H r u x) := by
  let e := Fintype.equivFin I
  have h0 := h (Fintype.card I) (r ∘ e.symm) (u ∘ e.symm) (b ∘ e.symm) (fun j=>hu _)
  unfold reflectPanelQuad at h0 ⊢
  have E (j k : I) : clonePrimalMarkedReflectPanel hβ H (r ∘ e.symm) (u ∘ e.symm) x (e j,e k) =
      clonePrimalMarkedReflectPanel hβ H r u x (j,k) := by simp [clonePrimalMarkedReflectPanel]
  simp_rw [← (Equiv.sum_comp e _)] at h0
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,E] using h0

theorem clone_primal_marked_reflected_dual_radius_lower {Γ β : ℝ}
    {K : Kern} (hΓ : 0≤Γ) (hβ : 0<β)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ (a d m : ℕ) (r : Fin m ↪ ℕ)
      (_hr : ∀ j,r j≠a) (u b : Fin d→ℝ) (v : Fin m→ℝ),
      (∀ j,u j∈Icc (0:ℝ) (β/2)) →
      (∑ j,b j)^2*(2*(∑ j,v j*cloneRetainedScalar hβ x a (r j))-
        reflectPanelQuad v (fun j=>if j.1=j.2 then 1 else cloneRetainedScalar hβ x (r j.1) (r j.2))) ≤
        reflectPanelQuad b (fun j=>H x a (u j.1+u j.2)) := by
  filter_upwards [clone_primal_marked_reflection_all hΓ hβ hRP N hN i hρ H hClock,
    r102_actual_marked_retained_scalar_symmetry hΓ hβ N i hρ,hClock] with x hp hs hc
  intro a d m r hr u b v hu
  let Q (j : Fin d×Fin d) := H x a (u j.1+u j.2)
  let C (j : Fin m×Fin m) := if j.1=j.2 then H x (r j.1) (β/2)
    else cloneRetainedScalar hβ x (r j.1) (r j.2)
  let R (j : Fin m) := cloneRetainedScalar hβ x a (r j)
  have hc j : C (j,j)≤1 := by simpa only [C,if_true] using (abs_le.mp (hc.bound (r j) (β/2) ⟨by positivity,by linarith [hβ.le]⟩)).2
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
    have hP := clone_primal_marked_reflect_arbitrary_labels hβ x (H x) hp lab time coeff htime
    have h11 (j k : Fin d) : clonePrimalMarkedReflectPanel hβ (H x) lab time x (.inl j,.inl k)=Q (j,k) := by
      simp [clonePrimalMarkedReflectPanel,lab,time,Q]
    have h12 (j : Fin d) (k : Fin m) : clonePrimalMarkedReflectPanel hβ (H x) lab time x (.inl j,.inr k)=R k := by
      simp [clonePrimalMarkedReflectPanel,lab,R,cloneRetainedScalar,(hr k).symm]
    have h21 (j : Fin m) (k : Fin d) : clonePrimalMarkedReflectPanel hβ (H x) lab time x (.inr j,.inl k)=R j := by
      have he : clonePrimalMarkedReflectPanel hβ (H x) lab time x (.inr j,.inl k) =
          cloneRetainedScalar hβ x (r j) a := by
        simp [clonePrimalMarkedReflectPanel,lab,hr j,cloneRetainedScalar]
      exact he.trans (hs (r j) a)
    have h22 (j k : Fin m) : clonePrimalMarkedReflectPanel hβ (H x) lab time x (.inr j,.inr k)=C (j,k) := by
      by_cases e : j=k
      · subst k
        simp [clonePrimalMarkedReflectPanel,lab,time,C,show β/4+β/4=β/2 by ring]
      · have h : r j≠r k := fun h=>e (r.injective h)
        simp [clonePrimalMarkedReflectPanel,lab,C,cloneRetainedScalar,e,h]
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

theorem clone_primal_marked_reflected_dual_radius_residual {Γ β : ℝ}
    {K : Kern} (hΓ : 0≤Γ) (hβ : 0<β)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ a : ℕ,
      0≤cloneActualDualRadius hβ x a ∧
      cloneActualDualRadius hβ x a≤H x a (β/2) ∧
      HankelPositive β (fun t=>H x a t-cloneActualDualRadius hβ x a) := by
  filter_upwards [clone_primal_marked_reflected_dual_radius_lower hΓ hβ hRP N hN i hρ H hClock] with x hx
  intro a
  let S := cloneDualRadiusCandidates hβ x a
  let U := H x a
  let R := cloneActualDualRadius hβ x a
  have h0 : 0∈S := clone_dual_radius_zero_mem hβ x a
  have hB (y : ℝ) (hy : y∈S) : y≤U (β/2) := by
    obtain ⟨m,r,hr,v,he⟩ := hy
    rw [he]
    have hU : β/4∈Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith [hβ.le]⟩
    have e := hx a 1 m r hr (fun _=>β/4) (fun _=>1) v (fun _=>hU)
    simpa [reflectPanelQuad,U,show β/4+β/4=β/2 by ring] using e
  have hBdd : BddAbove S := ⟨U (β/2),fun y hy=>hB y hy⟩
  refine ⟨le_csSup hBdd h0,csSup_le ⟨0,h0⟩ hB,?_⟩
  intro d u b hu
  rw [hankel_sub_const]
  apply sub_nonneg.mpr
  let w := (∑ j,b j)^2
  have hQ (s : ℝ) (hs : s∈S) : w*s≤hankel U u b := by
    obtain ⟨m,r,hr,v,he⟩ := hs
    rw [he]
    exact hx a d m r hr u b v hu
  change R*w≤hankel U u b
  by_cases hw : w=0
  · rw [hw,mul_zero]
    simpa only [hw,zero_mul] using hQ 0 h0
  · have hw' : 0<w := lt_of_le_of_ne (sq_nonneg _) (fun h=>hw h.symm)
    apply (le_div_iff₀ hw').mp
    refine csSup_le ⟨0,h0⟩ fun s hs=>(le_div_iff₀ hw').mpr ?_
    simpa only [mul_comm] using hQ s hs

end SK
end
end
#print axioms SK.clone_primal_marked_reflection_all
#print axioms SK.clone_primal_marked_reflected_dual_radius_lower
#print axioms SK.clone_primal_marked_reflected_dual_radius_residual
