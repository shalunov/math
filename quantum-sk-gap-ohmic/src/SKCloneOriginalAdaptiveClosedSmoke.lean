module
public import SKCloneOriginalEndpointFinalSmoke
public import SKCloneOriginalAdaptiveFiberSmoke

/- BEGIN EXACT SOURCE SKCloneOriginalUniformFiberThresholdClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d m : ℕ}

/-- The signed retained support threshold has one physical
neighborhood independent of the replica embedding. This permits
an embedding chosen adaptively from the same full block fiber,
and permits Pass13's integration over tableLaw afterwards. -/
theorem clone_original_retained_uniform_fiber_threshold_closed
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ν))
    (word : Fin m→Fin d) {b bB : ℝ} (hb : b≠bB)
    (hPred : Tendsto (fun k=>
        let a := clockIndex k s
        let c := clockIndex k T
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let X := (β^2/2) • ρ
        let F := printedScalarTerminal Γ β X (level k c)
        pull r w a (heatTower w' (fun _=>r) (c-a) F)
          (fun y=>∏ i,pull r w' (c-a) F
            (cloneOriginalSingleSpinRead hΓ hβ X (level k c) (cloneOriginalPerCopyWord β word i)) y) 0)
        atTop (𝓝 bB)) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∃ ε>0,∀ (r : Fin d ↪ ℕ) x, x∈(ν : Measure CloneRetained).support →
      (∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε) →
      (b-bB)*(x.2 (cloneGlobalMomentKey r word)).2.val≤(b-bB)*b := by
  intro D
  let θ := b-bB
  have hθ : θ≠0 := sub_ne_zero.mpr hb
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
  have hGood := clone_original_retained_pressure_limit_closed (α:=α) hΓ hβ hd hs hT hsT hqT hα hα0
    ρ hρ hOpt hContact word θ ε hε.le hPred ζ hζ
  have hOrigin := marked_pressure_limit hΓ hβ (physicalF_exact hΓ hβ) 0
  change Tendsto (fun n=>(∫ g,samplePressure Γ β 1 0 g 0 ∂disorder n)) atTop
    (𝓝 (envelope β (physicalF Γ β) 0)) at hOrigin
  have hLift := (hOrigin.comp hN).eventually (lt_mem_nhds
    (show envelope β (physicalF Γ β) 0-θ^2/(32*d)<envelope β (physicalF Γ β) 0 from
      sub_lt_self _ (div_pos hsθ (by positivity))))
  have hAll : ∀ᶠ k in atTop,
    cloneFreeGroup (N k) (Fin d) Γ β (cloneExactGroupWindow β D ε)≠0 →
    (∫ g,cloneRestrictedSamplePressure Γ β θ D ε word g ∂disorder (N k))-
      (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g 0 ∂disorder (N k))-θ*b+((d:ℝ)+1)*τ≤-ξ := by
    filter_upwards [hN.eventually hGood,hLift] with k hk hh hp
    have e := hk hp
    have hmul := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg d : (0:ℝ)≤d)
    rw [mul_sub,rb'] at hmul
    rw [rQuad] at e
    change (∫ g,cloneRestrictedSamplePressure Γ β θ D ε word g ∂disorder (N k))≤
      (d:ℝ)*envelope β (physicalF Γ β) 0+θ*bB+θ^2/2+θ^2/64+ζ at e
    change (d:ℝ)*envelope β (physicalF Γ β) 0-θ^2/32≤
      (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g 0 ∂disorder (N k)) at hmul
    dsimp only [ζ,ξ] at e ⊢
    linarith only [e,hmul,eB,rb,hsθ]
  have hz := clone_original_signed_tail_of_eventual_quenched_gap (θ:=θ) (ε:=ε) (b:=b)
    (τ:=τ) (η:=ξ) hΓ hβ hξ hτ N hN word D hAll
  exact ⟨ε,hε,fun r=>clone_retained_support_fiber_signed_of_tail hΓ hβ N i hν r word D ε b θ hz⟩

end SK
end
end
#print axioms SK.clone_original_retained_uniform_fiber_threshold_closed

/- END EXACT SOURCE SKCloneOriginalUniformFiberThresholdClosed.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalApproachingFiberClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d : ℕ}

/-- The unmarked physical grouping remains valid along actual
approaching embeddings on one block fiber. The conditional
table can be exactly Pass13's tableLaw: the only needed premise
is its existing almost-everywhere original support property.
There is no new conditional independence or marked-law premise. -/
theorem clone_original_approaching_group_fiber_closed
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ν))
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ ((β^2/2) • ρ) α η) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ ((β^2/2) • ρ) α s L ∧
      ∀ {A : (ℕ×ℕ)→Kern} {κ : Measure CloneNativeTable} [IsProbabilityMeasure κ],
        (∀ᵐ u ∂κ,(A,u)∈(ν : Measure CloneRetained).support) →
        ∀ (r : ℕ→(Fin d ↪ ℕ)),
        (∀ j : Fin d×Fin d,Tendsto (fun n=>A (r n j.1,r n j.2)) atTop (𝓝 (D j))) →
        ∀ (m : ℕ) (word : Fin m→Fin d),
        Tendsto (fun n=>∫ u,(u (cloneGlobalMomentKey (r n) word)).2.val ∂κ)
          atTop (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure)) := by
  intro D
  let X := (β^2/2) • ρ
  obtain ⟨L,hL,hE⟩ := clone_original_actual_continuation_grid_closed (α:=α) hΓ hβ X hs
  have hCert : cloneOriginalContinuationCertificate hΓ hβ X α s L := hE
  refine ⟨L,hL,hCert,?_⟩
  intro A κ hκ hU r hr m word
  have hWord := clone_original_per_copy_word β word
  obtain ⟨K,hK,hCert',hPred⟩ := clone_original_actual_grouped_cut_limit_closed (α:=α) hΓ hβ X hs hT hsT hqT hα
    (cloneOriginalPerCopyWord β word) hWord.1 hWord.2.1 hη
  have e := clone_original_continuation_certificate_unique hΓ hβ X α s L K hCert hCert'
  rw [← e] at hPred
  let bB := ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure
  let J := fun n=>∫ u,(u (cloneGlobalMomentKey (r n) word)).2.val ∂κ
  change Tendsto J atTop (𝓝 bB)
  refine Metric.tendsto_nhds.mpr (fun ε he=>?_ )
  have hbU : bB+ε/2≠bB := by linarith
  have hbL : bB-ε/2≠bB := by linarith
  obtain ⟨δU,hδU,hUpper⟩ := clone_original_retained_uniform_fiber_threshold_closed (α:=α) hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν word hbU hPred
  obtain ⟨δL,hδL,hLower⟩ := clone_original_retained_uniform_fiber_threshold_closed (α:=α) hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν word hbL hPred
  have hApproach {δ : ℝ} (he : 0<δ) : ∀ᶠ n in atTop,∀ j : Fin d×Fin d,
      ‖A (r n j.1,r n j.2)-D j‖<δ := by
    rw [Filter.eventually_all]
    intro j
    have hh := Metric.tendsto_nhds.mp (hr j) δ he
    simpa only [dist_eq_norm] using hh
  filter_upwards [hApproach hδU,hApproach hδL] with n hnU hnL
  let C := fun u : CloneNativeTable=>(u (cloneGlobalMomentKey (r n) word)).2.val
  have hCm : Measurable C :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply _))
  have hCi : Integrable C κ :=
    (integrable_const (1:ℝ)).mono' hCm.aestronglyMeasurable (ae_of_all _ (fun u=>by
      rw [Real.norm_eq_abs,abs_le]
      exact (u (cloneGlobalMomentKey (r n) word)).2.property))
  have hU' : C≤ᵐ[κ] (fun _=>bB+ε/2) := by
    filter_upwards [hU] with u hu
    have p := hUpper (r n) (A,u) hu hnU
    change ((bB+ε/2)-bB)*C u≤((bB+ε/2)-bB)*(bB+ε/2) at p
    exact (mul_le_mul_iff_of_pos_left (by linarith : 0<((bB+ε/2)-bB))).mp p
  have hL' : (fun _=>bB-ε/2)≤ᵐ[κ] C := by
    filter_upwards [hU] with u hu
    have p := hLower (r n) (A,u) hu hnL
    change ((bB-ε/2)-bB)*C u≤((bB-ε/2)-bB)*(bB-ε/2) at p
    apply le_of_mul_le_mul_left _ (show 0 < -((bB-ε/2)-bB) by linarith)
    nlinarith only [p]
  have h₀ := integral_mono_ae (integrable_const (bB-ε/2)) hCi hL'
  have h₁ := integral_mono_ae hCi (integrable_const (bB+ε/2)) hU'
  simp only [integral_const,probReal_univ,one_smul] at h₀ h₁
  change bB-ε/2≤J n at h₀
  change J n≤bB+ε/2 at h₁
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₀,h₁,he]

end SK
end
end
#print axioms SK.clone_original_approaching_group_fiber_closed

/- END EXACT SOURCE SKCloneOriginalApproachingFiberClosed.lean -/
