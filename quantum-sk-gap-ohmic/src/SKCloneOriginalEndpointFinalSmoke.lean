module
public import SKCloneOriginalEndpointMiddleSmoke
public import SKCloneGroupedThermoOrder

/- BEGIN EXACT SOURCE SKCloneOriginalRetainedPressureClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β T s q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {d : ℕ} {W : Type} [Fintype W]

/-- Exact original grouped pressure of a fixed literal retained
center. A rank approximation is chosen at each fixed mesh and
then volume goes first; the final RHS contains neither a rank
nor an arity error or a virtual-cell mismatch. -/
theorem clone_original_retained_pressure_limit_closed
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (word : W→Fin d) (θ E : ℝ) (hE : 0≤E) {bB : ℝ}
    (hPred : Tendsto (fun k=>
        let a := clockIndex k s
        let b := clockIndex k T
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let X := (β^2/2) • ρ
        let F := printedScalarTerminal Γ β X (level k b)
        pull r w a (heatTower w' (fun _=>r) (b-a) F)
          (fun y=>∏ i,pull r w' (b-a) F
            (cloneOriginalSingleSpinRead hΓ hβ X (level k b) (cloneOriginalPerCopyWord β word i)) y) 0)
        atTop (𝓝 bB))
    (δ : ℝ) (hδ : 0<δ) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∀ᶠ n in atTop,cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D E)≠0→
      (∫ g,cloneRestrictedSamplePressure Γ β θ D E word g ∂disorder n)≤
        (d:ℝ)*envelope β (physicalF Γ β) 0+θ*bB+θ^2/2+β^2*(d:ℝ)^2*E^2/4+δ := by
  intro D
  let a := fun k=>clockIndex k s
  let b := fun k=>clockIndex k T
  let w := fun k=>slabMass α k
  let w' := fun k j=>w k (a k+j)
  let r := width β
  let X := (β^2/2) • ρ
  let F := fun k=>printedScalarTerminal Γ β X (level k (b k))
  let P := fun k=>pull (r k) (w k) (a k) (heatTower (w' k) (fun _=>r k) (b k-a k) (F k))
    (fun y=>∏ i,pull (r k) (w' k) (b k-a k) (F k)
      (cloneOriginalSingleSpinRead hΓ hβ X (level k (b k)) (cloneOriginalPerCopyWord β word i)) y) 0
  change Tendsto P atTop (𝓝 bB) at hPred
  let Tgt := (d:ℝ)*envelope β (physicalF Γ β) 0
  let Z := fun k=>cloneOriginalScalarGroupReference Γ β d ρ α k+(d:ℝ)*(2*heatModulus (r k))
  have hZ := (clone_original_continuum_reference_contact hΓ hβ d ρ
    hα0 hContact hOpt).add ((modulus_vanish β).const_mul (d:ℝ))
  rw [mul_zero,add_zero] at hZ
  change Tendsto Z atTop (𝓝 Tgt) at hZ
  let ν := fun k : ℕ=>1/((k:ℝ)+1)
  have hν : Tendsto ν atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx (k : ℕ) := clone_original_prevolume_center_approx (T:=T) hβ ρ (ε:=ν k) (by unfold ν; positivity)
  choose p u hU using hx
  let ρ' := fun k=>cloneFiniteTerminalCenter hβ T (u k) (ρ-T • probeMark hβ 0)
  let e := fun k=>‖ρ-ρ' k‖
  have he : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) (fun k=>(hU k).le) hν
  have ha := tracks_floor (r:=fun _=>s) (fun _=>hs) tendsto_const_nhds
  let g := fun k=>|s-level k (a k)|
  have hg : Tendsto g atTop (𝓝 0) := by
    have e' := (ha.2.const_sub s).abs
    simpa only [g,sub_self,abs_zero] using e'
  let B := fun k=>(d:ℝ)*β^2/2*e k+(d:ℝ)*β^2/4*(e k*(2*‖ρ‖+e k))
  let E' := fun k=>B k+β^2*(d:ℝ)^2*(E+(e k+g k))^2/4
  have hB := (he.const_mul ((d:ℝ)*β^2/2)).add ((he.mul (he.const_add (2*‖ρ‖))).const_mul ((d:ℝ)*β^2/4))
  simp only [mul_zero,zero_add,add_zero] at hB
  have hE' := hB.add (((((he.add hg).const_add E).pow 2).const_mul (β^2*(d:ℝ)^2)).div_const 4)
  simp only [zero_mul,mul_zero,zero_add,add_zero] at hE'
  change Tendsto E' atTop (𝓝 (β^2*(d:ℝ)^2*E^2/4)) at hE'
  let L := fun k=>
    let t := cloneOriginalUniformCut k (b k) T
    let w := clonePhysicalGroupWeight d (b k+1) (level k (a k)) t (cloneOriginalUniformCutMass α k (b k))
    let R := cloneCompensatorSlope d (b k+1) β (level k (a k)) (probeMark hβ 0) (ρ' k) t
    ∑ j∈Finset.range (b k+2),levelFee (w j) (R j)
  let ω := fun n : ℕ=>(Real.sqrt (n:ℝ))⁻¹
  have hω : Tendsto ω atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply clone_group_n_first_limit_wall (P:=fun n=>
    ∫ g,cloneRestrictedSamplePressure Γ β θ D E word g ∂disorder n)
    (PositivePrior:=fun n=>cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D E)≠0)
    (L:=L) (θ:=θ) (c:=θ^2/2) hZ hPred hE' hω _ δ hδ
  intro k
  have hma := clone_original_floor_mesh_closed hs hT hsT k
  have hbase := clone_original_group_cut_baseline_upper_closed (α:=α) hΓ hβ hT hqT hα d k ρ
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hp
  have hn':0<n := hn
  have f := clone_original_retargeted_pressure (θ:=θ) hΓ hβ hn' hd hE k (b k) (a k)
    hma.1 hma.2 ρ hρ (u k) word α hp
  let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range (b k),slabMass α k j*squareStep k j)+
    ‖ρ‖^2-level k (b k)^2)
  change _≤(n:ℝ)*((d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost+θ*P k+θ^2/2+B k)+
    Real.sqrt n*L k+(n:ℝ)*β^2*(d:ℝ)^2*(E+(e k+g k))^2/4 at f
  change (d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost≤
    cloneOriginalScalarGroupReference Γ β d ρ α k+(d:ℝ)*2*heatModulus (r k) at hbase
  have hbase' : (d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost≤Z k :=
    hbase.trans_eq (by unfold Z; ring)
  have heq : (n:ℝ)*(L k*ω n)=Real.sqrt n*L k := by
    have hS := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
    have hS₀ : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn')
    unfold ω
    calc
      _ = L k*(Real.sqrt (n:ℝ))^2*(Real.sqrt (n:ℝ))⁻¹ := by rw [hS]; ring
      _ = _ := by field_simp [hS₀.ne']
  have hmul := mul_le_mul_of_nonneg_left hbase' (Nat.cast_nonneg n : (0:ℝ)≤n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast hn')
  unfold E'
  nlinarith only [f,hmul,heq]

end SK
end
end
#print axioms SK.clone_original_retained_pressure_limit_closed

/- END EXACT SOURCE SKCloneOriginalRetainedPressureClosed.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalRetainedFiberEqualityClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d m : ℕ}

/-- Exact original R102 group fiber identity for a fixed genuine
stationary center/contact and the physically realizable common
split, including the saturated endpoint. The law is the actual Pass12 one-site
kernel mixed over the very same forward split marginal. The
support tested here is the original, unmarked physical retained
law, not separately conditioned cumulants or resampled clones. -/
theorem clone_original_retained_fiber_monomial_identity_closed
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ν))
    (r : Fin d ↪ ℕ) (word : Fin m→Fin d)
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ ((β^2/2) • ρ) α η) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ ((β^2/2) • ρ) α s L ∧
      ∀ x∈(ν : Measure CloneRetained).support,
        (∀ j : Fin d×Fin d,x.1 (r j.1,r j.2)=D j) →
        (x.2 (cloneGlobalMomentKey r word)).2.val=
          ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure := by
  intro D
  let X := (β^2/2) • ρ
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
  have hSup := clone_retained_support_fiber_signed_of_tail hΓ hβ N i hν r word D ε b θ hz
  have hNear (j : Fin d×Fin d) : ‖x.1 (r j.1,r j.2)-D j‖<ε := by
    rw [hD j,sub_self,norm_zero]
    exact hε
  have reach := hSup x hx hNear
  change θ*M≤θ*b at reach
  nlinarith only [reach,eM,hsθ]

end SK
end
end
#print axioms SK.clone_original_retained_fiber_monomial_identity_closed

/- END EXACT SOURCE SKCloneOriginalRetainedFiberEqualityClosed.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalAllWordsFiberClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d : ℕ}

/-- The one original unmarked physical conditional spin law
is fixed before the arity and the moment word are chosen.
The support statement applies every word to the same actual
retained original replica law, with the same common split bias. -/
theorem clone_original_retained_fiber_all_words_closed
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ν))
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ ((β^2/2) • ρ) α η) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ ((β^2/2) • ρ) α s L ∧
      ∀ (m : ℕ) (r : Fin d ↪ ℕ) (word : Fin m→Fin d) (x : CloneRetained),x∈(ν : Measure CloneRetained).support→
        (∀ j : Fin d×Fin d,x.1 (r j.1,r j.2)=D j) →
        (x.2 (cloneGlobalMomentKey r word)).2.val=
          ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure := by
  intro D
  let X := (β^2/2) • ρ
  obtain ⟨L,hL,hE⟩ := clone_original_actual_continuation_grid_closed (α:=α) hΓ hβ X hs
  have hCert : cloneOriginalContinuationCertificate hΓ hβ X α s L := hE
  refine ⟨L,hL,hCert,fun m r word x hx hD=>?_⟩
  obtain ⟨K,hK,hCert',hEq⟩ := clone_original_retained_fiber_monomial_identity_closed hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν r word hη
  have e := clone_original_continuation_certificate_unique hΓ hβ X α s L K hCert hCert'
  rw [e]
  exact hEq x hx hD

end SK
end
end
#print axioms SK.clone_original_retained_fiber_all_words_closed

/- END EXACT SOURCE SKCloneOriginalAllWordsFiberClosed.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalAllArityFiberClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- One actual original physical continuation kernel is fixed
simultaneously for all tested group arities and all moment words. -/
theorem clone_original_retained_fiber_all_arities_closed
    (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) {ν : ProbabilityMeasure CloneRetained}
    (hν : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ν))
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ ((β^2/2) • ρ) α η) :
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ ((β^2/2) • ρ) α s L ∧
      ∀ (d : ℕ),0<d→∀ (m : ℕ) (r : Fin d ↪ ℕ) (word : Fin m→Fin d)
      (x : CloneRetained),x∈(ν : Measure CloneRetained).support→
        (∀ j : Fin d×Fin d,
          x.1 (r j.1,r j.2)=cloneGroupTerminal d (probeMark hβ 0) ρ s j) →
        (x.2 (cloneGlobalMomentKey r word)).2.val=
          ∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(η s).toMeasure := by
  let X := (β^2/2) • ρ
  obtain ⟨L,hL,hC⟩ := clone_original_actual_continuation_grid_closed (α:=α) hΓ hβ X hs
  have hCert : cloneOriginalContinuationCertificate hΓ hβ X α s L := hC
  refine ⟨L,hL,hCert,fun d hd m r word x hx hD=>?_⟩
  obtain ⟨K,hK,hCert',hEq⟩ := clone_original_retained_fiber_all_words_closed hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν hη
  have eq := clone_original_continuation_certificate_unique hΓ hβ X α s L K hCert hCert'
  rw [eq]
  exact hEq m r word x hx hD

end SK
end
end
#print axioms SK.clone_original_retained_fiber_all_arities_closed

/- END EXACT SOURCE SKCloneOriginalAllArityFiberClosed.lean -/
