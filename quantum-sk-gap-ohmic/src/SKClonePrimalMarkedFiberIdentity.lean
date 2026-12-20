module
public import SKClonePrimalMarkedFiberTail
public import SKClonePrimalMarkedThermodynamicUpper

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

set_option maxHeartbeats 2400000
variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d m : ℕ}

/-- Exact written grouped monomial prediction on the support of the
original fixed external-mark array. This is the empirical side of
the single-site restoration identity: it does NOT identify the
marked restored thermal/directing law by assuming it. -/
theorem clone_primal_marked_retained_fiber_monomial_identity
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (K₀ ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : ρ∈optimizerSet β (physicalF Γ β) K₀)
    (hContact : continuumPrice Γ β (shiftedMark (β^2/4) K₀ ρ) α=physicalF Γ β (shiftedMark (β^2/4) K₀ ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 K₀ (i k)) atTop (𝓝 ν))
    (r : Fin d ↪ ℕ) (word : Fin m→Fin d)
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ (clonePrimalMarkedTouch β K₀ ρ) α η) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ (clonePrimalMarkedTouch β K₀ ρ) α s L ∧
      ∀ x∈(ν : Measure CloneRetained).support,
        (∀ j : Fin d×Fin d,x.1 (r j.1,r j.2)=D j) →
        (x.2 (cloneGlobalMomentKey r word)).2.val=
          ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure := by
  intro D
  let X := clonePrimalMarkedTouch β K₀ ρ
  have hWord := clone_original_per_copy_word β word
  obtain ⟨L,hL,hCert,hPred⟩ := clone_original_actual_grouped_cut_limit_closed (α:=α) hΓ hβ X hs hT hsT hqT hα
    (cloneOriginalPerCopyWord β word) hWord.1 hWord.2.1 hη
  let bB := ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure
  refine ⟨L,hL,hCert,fun x hx hD=>?_⟩
  let M := (x.2 (cloneGlobalMomentKey r word)).2.val
  change M=bB
  by_contra hne
  let b := (M+bB)/2
  let θ := b-bB
  have hθ : θ≠0 := by
    intro e
    have hh : M=bB := by dsimp only [θ,b] at e; linarith only [e]
    exact hne hh
  have hsθ : 0<θ^2 := sq_pos_of_ne_zero hθ
  have hdR : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let ε := |θ|/(4*β*d)
  let τ := θ^2/(32*((d:ℝ)+1))
  let ζ := θ^2/32
  let ξ := θ^2/8
  have hε : 0<ε := div_pos (abs_pos.mpr hθ) (by positivity)
  have hτ : 0<τ := div_pos hsθ (by positivity)
  have hζ : 0<ζ := div_pos hsθ (by norm_num)
  have hξ : 0<ξ := div_pos hsθ (by norm_num)
  have rQuad : β^2*(d:ℝ)^2*ε^2/4=θ^2/64 := by
    unfold ε
    rw [div_pow,sq_abs]
    field_simp [hβ.ne',hdR.ne']
    ring
  have rb : ((d:ℝ)+1)*τ=θ^2/32 := by
    unfold τ
    field_simp [show (d:ℝ)+1≠0 by positivity]
  have rb' : (d:ℝ)*(θ^2/(32*d))=θ^2/32 := by
    field_simp [hdR.ne']
  have eB : θ*b-θ*bB=θ^2 := by unfold θ; ring
  have eM : θ*(M-b)=θ^2 := by unfold θ b; ring
  have hGood := clone_primal_marked_retained_pressure_limit (α:=α) hΓ hβ hd hs hT hsT hqT hα hα0
    K₀ ρ hρ hOpt hContact word θ ε hε.le hPred ζ hζ
  have hOrigin := marked_pressure_limit hΓ hβ (physicalF_exact hΓ hβ) K₀
  change Tendsto (fun n=>(∫ g,samplePressure Γ β 1 0 g K₀ ∂disorder n)) atTop
    (𝓝 (envelope β (physicalF Γ β) K₀)) at hOrigin
  have hLift := (hOrigin.comp hN).eventually (lt_mem_nhds
    (show envelope β (physicalF Γ β) K₀-θ^2/(32*d)<envelope β (physicalF Γ β) K₀ from
      sub_lt_self _ (div_pos hsθ (by positivity))))
  have hAll : ∀ᶠ k in atTop,
    cloneFreeGroup (N k) (Fin d) Γ β (cloneExactGroupWindow β D ε)≠0 →
    (∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D ε word g ∂disorder (N k))-
      (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g K₀ ∂disorder (N k))-θ*b+((d:ℝ)+1)*τ≤-ξ := by
    filter_upwards [hN.eventually hGood,hLift] with k hk hh hp
    have e := hk hp
    have hmul := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg d : (0:ℝ)≤d)
    rw [mul_sub,rb'] at hmul
    rw [rQuad] at e
    change (∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D ε word g ∂disorder (N k))≤
      (d:ℝ)*envelope β (physicalF Γ β) K₀+θ*bB+θ^2/2+θ^2/64+ζ at e
    change (d:ℝ)*envelope β (physicalF Γ β) K₀-θ^2/32≤
      (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g K₀ ∂disorder (N k)) at hmul
    dsimp only [ζ,ξ] at e ⊢
    linarith only [e,hmul,eB,rb,hsθ]
  have hz := clone_primal_marked_signed_tail_of_quenched_gap (θ:=θ) (ε:=ε) (b:=b)
    (τ:=τ) (η:=ξ) hΓ hβ hξ hτ K₀ N hN word D hAll
  have hSup := clone_primal_marked_retained_support_fiber_signed hΓ hβ K₀ N i hν r word D ε b θ hz
  have hNear (j : Fin d×Fin d) : ‖x.1 (r j.1,r j.2)-D j‖<ε := by
    rw [hD j,sub_self,norm_zero]
    exact hε
  have reach := hSup x hx hNear
  change θ*M≤θ*b at reach
  nlinarith only [reach,eM,hsθ]


end SK
end
end
#print axioms SK.clone_primal_marked_retained_fiber_monomial_identity
