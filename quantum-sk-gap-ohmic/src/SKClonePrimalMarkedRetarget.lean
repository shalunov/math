module
public import SKClonePrimalMarkedFinitePhysicalPrice
public import SKClonePrimalMarkedPressureComparison
public import SKCloneMarkedPriceAndLikelihoodShift
public import SKCloneOriginalPhysicalPredictedFiberSmoke
public import SKCloneOriginalEndpointCoreSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators RealInnerProductSpace
namespace SK
set_option maxHeartbeats 2000000
variable {n d : ℕ} {I W : Type} [Fintype I] [Fintype W]

/-- Strong finite-rank retargeting changes only the physical block
approximation; the same literal external K₀ is fixed throughout. -/
theorem clone_primal_marked_retargeted_pressure {Γ β T s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hn : 0<n) (hd : 0<d) (hε : 0≤ε) (k b a : ℕ) (ha : a≤b) (hT : level k b≤T)
    (K₀ ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0)) (u : I→ClockVector)
    (word : W→Fin d) (α : Measure ↥Band) [IsProbabilityMeasure α]
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0) ρ s) ε)≠0) :
    let P₀ := probeMark hβ 0
    let ρ' := cloneFiniteTerminalCenter hβ T u (ρ-T • P₀)
    let X := clonePrimalMarkedTouch β K₀ ρ
    let sₖ := level k a
    let t := cloneOriginalUniformCut k b T
    let w := clonePhysicalGroupWeight d (b+1) sₖ t (cloneOriginalUniformCutMass α k b)
    let R := cloneCompensatorSlope d (b+1) β sₖ P₀ ρ' t
    let q := level k b
    let Fq := printedScalarTerminal Γ β X q
    let r := width β k
    let w₀ := slabMass α k
    let w₁ := fun j=>w₀ (a+j)
    let P := pull r w₀ a (heatTower w₁ (fun _=>r) (b-a) Fq)
      (fun y=>∏ i,pull r w₁ (b-a) Fq
        (cloneOriginalSingleSpinRead hΓ hβ X q (cloneOriginalPerCopyWord β word i)) y) 0
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+‖ρ‖^2-q^2)
    let e := ‖ρ-ρ'‖
    let Δ := (d:ℝ)*β^2/2*e+(d:ℝ)*β^2/4*(e*(2*‖ρ‖+e))
    (n:ℝ)*(∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ (cloneGroupTerminal d P₀ ρ s) ε word g ∂disorder n)
      ≤ (n:ℝ)*((d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0-cost+θ*P+θ^2/2+Δ)+
        Real.sqrt n*(∑ j∈Finset.range (b+2),levelFee (w j) (R j))+
        (n:ℝ)*β^2*(d:ℝ)^2*(ε+(e+|s-sₖ|))^2/4 := by
  intro P₀ ρ' X sₖ t w R q Fq r w₀ w₁ P cost e Δ
  let U := clonePhysicalStaticDriver (d:=d) (cloneOriginalCommonWidth β sₖ t) (cloneOriginalPrivateWidth β sₖ t)
  let B := clonePhysicalTerminalMonomial β word
  let Fθ := cloneActualTerminalLog Γ β X T θ B
  let F := cloneActualTerminalLog Γ β X T 0 B
  let K := cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T
  let Z := fun y=>∫ p,B p ∂K y
  let D := cloneGroupTerminal d P₀ ρ s
  let D' := cloneGroupTerminal d P₀ ρ' sₖ
  let ε' := ε+(e+|s-sₖ|)
  let X' := clonePrimalMarkedTouch β K₀ ρ'
  have he : 0≤ε' := by unfold ε' e; positivity
  have win : cloneExactGroupWindow (n:=n) β D ε⊆cloneExactGroupWindow β D' ε' :=
    clone_original_group_center_retarget P₀ ρ ρ' (clone_static_probe_unit hβ) s sₖ ε
  have hE' : cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D' ε')≠0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le (measure_mono win))
  have hWin := integral_mono
    ((clone_primal_marked_restricted_sample_ltwo hΓ hβ hn K₀ D ε θ word hE).integrable (by norm_num))
    ((clone_primal_marked_restricted_sample_ltwo hΓ hβ hn K₀ D' ε' θ word hE').integrable (by norm_num))
    (clone_primal_marked_restricted_pressure_window_le hΓ hβ hn K₀ word win hE)
  have hClock := clone_original_uniform_cut_clock k b a T ha hT
  have ht : t 0=0 := hClock.1
  have ha' : t a=sₖ := hClock.2.1
  have hTb : t (b+1)=T := hClock.2.2.1
  have hTb' : t (b+2)=T := hClock.2.2.2.1
  have hm : Monotone t := hClock.2.2.2.2
  have hs : 0≤sₖ := by unfold sₖ level; positivity
  have hST : sₖ≤t (b+1) := ha'.symm.le.trans (hm (by omega))
  have hL : t (b+1+1)=t (b+1) := hTb'.trans hTb.symm
  have hA' := clone_original_uniform_cut_mass (α:=α) k b
  have hw := clone_physical_group_weight_bounds d (b+1) hd sₖ t _ hA'.1 hA'.2 hm
  have hF₀ := clone_primal_marked_finite_physical_group_price (θ:=θ) hΓ hβ hs he hn K₀ (b+1) t
    ht hm hST hL u hρ word w (fun j=>(hw.1 j).1) (fun j=>(hw.1 j).2) (fun j=>hw.2 (Nat.le_succ j))
  simp only [hTb] at hF₀
  have hF₁ := hF₀ hE'
  let cost' := ∑ j∈Finset.range (b+2),w j*(R j)^2/2
  change (n:ℝ)*(∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D' ε' word g ∂disorder n) ≤
    (n:ℝ)*(cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0-cost')+
    Real.sqrt n*(∑ j∈Finset.range (b+2),levelFee (w j) (R j))+(n:ℝ)*β^2*(d:ℝ)^2*ε'^2/4 at hF₁
  have hP := clone_original_per_copy_word β word
  have hBm : Measurable B := by
    unfold B
    rw [hP.2.2]
    exact Finset.measurable_fun_prod _ (fun i _=>(hP.1 i).comp (measurable_pi_apply i))
  have hBc (p : Fin d→History 1) : |B p|≤1 := by
    unfold B
    rw [hP.2.2,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hP.2.1 i (p i))
  have hB : Tame B := ⟨hBm,1,hBc⟩
  have hM := clone_original_projected_price_stable hΓ hβ X X' T θ hBm hBc (b+2) U w
    (fun j=>(hw.1 j).1) 0
  have hX : ‖X-X'‖=β^2/2*e := by
    dsimp only [X,X',e,clonePrimalMarkedTouch]
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤β^2/2)]
  rw [hX,Fintype.card_fin] at hM
  have hCost := clone_original_uniform_cost_retarget (α:=α) (β:=β) (k:=k) hd ha P₀ ρ ρ'
    (clone_static_probe_unit hβ) hT (clone_static_terminal_norm_floor hβ ρ hρ)
    (clone_finite_center_norm hβ u hρ)
  have hCost₀ := clone_original_uniform_cut_exact_cost (α:=α) (β:=β) d k b a hd ha
    P₀ ρ (clone_static_probe_unit hβ) hT (clone_static_terminal_norm_floor hβ ρ hρ)
  let cost₀ := ∑ j∈Finset.range (b+2),w j*
    (cloneCompensatorSlope d (b+1) β sₖ P₀ ρ t j)^2/2
  change cost₀=cost at hCost₀
  change |cost₀-cost'|≤(d:ℝ)*β^2/4*(e*(2*‖ρ‖+e)) at hCost
  rw [hCost₀] at hCost
  have qF : controlledLog |printedScalarTerminal Γ β X T 0| (printedScalarTerminal Γ β X T) := by
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have hF : cloneVecControlled ((d:ℝ)*|printedScalarTerminal Γ β X T 0|) F := by
    rw [show F=fun y=>∑ i,printedScalarTerminal Γ β X T (y i) from
      funext (clone_actual_terminal_log_zero hΓ hβ X T B)]
    exact clone_separable_vector_control qF
  have hZ : Tame Z := by
    refine ⟨(hBm.stronglyMeasurable.integral_kernel (κ:=K)).measurable,1,fun y=>?_⟩
    have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
    change |∫ p,B p ∂K y|≤1
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1)
      (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact hBc p))).trans_eq (by simp)
  have ePred := clone_original_uniform_split_predictor hΓ hβ d k b a hd ha hT X _ hP.1 hP.2.1 α
  rw [← hP.2.2] at ePred
  change cloneGroupBackward F (b+2) U w 0=(d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0 ∧
    cloneGroupRead F Z (b+2) U w 0=P at ePred
  let η := cloneGroupBiasMarch hF (b+2) U w (fun j=>(hw.1 j).1)
  have hInt : Integrable B ((K ∘ₖ η) 0) := tame_int hB
  have read : (∫ p,B p ∂(K ∘ₖ η) 0)=P := by
    rw [Kernel.integral_comp hInt]
    exact (clone_group_read_march hF hZ (b+2) U w (fun j=>(hw.1 j).1) 0).symm.trans ePred.2
  have qBound := (clone_actual_group_read_bound hΓ hβ X T θ hBm hBc hF (b+2) U w hw.1 0).2
  change cloneGroupBackward Fθ (b+2) U w 0-cloneGroupBackward F (b+2) U w 0≤
    θ*(∫ p,B p ∂(K ∘ₖ η) 0)+θ^2/2 at qBound
  rw [read,ePred.1] at qBound
  have hNumer : cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0-cost'≤
      (d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0-cost+θ*P+θ^2/2+Δ := by
    change |cloneGroupBackward Fθ (b+2) U w 0-
      cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0|≤_ at hM
    unfold Δ
    linarith only [qBound,(abs_le.mp hM).1,(abs_le.mp hCost).2]
  have eN := mul_le_mul_of_nonneg_left hNumer (Nat.cast_nonneg n)
  exact (mul_le_mul_of_nonneg_left hWin (Nat.cast_nonneg _)).trans
    (hF₁.trans (add_le_add (add_le_add eN le_rfl) le_rfl))

section Baseline
variable {Γ β T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
theorem clone_primal_marked_group_cut_baseline_upper (hΓ : 0≤Γ) (hβ : 0<β)
    (hT : T∈Set.Icc (0:ℝ) 1) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
    (d k : ℕ) (K₀ ρ : Kern) :
    let X := clonePrimalMarkedTouch β K₀ ρ
    let b := clockIndex k T
    let F := printedScalarTerminal Γ β X (level k b)
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+
      ‖ρ‖^2-level k b^2)
    (d:ℝ)*heatTower (slabMass α k) (fun _=>width β k) b F 0-cost≤
      clonePrimalMarkedScalarReference Γ β d K₀ ρ α k+(d:ℝ)*2*heatModulus (width β k) := by
  intro X b F cost
  have hb := (left_index k hT).1
  have e := (clone_original_scalar_cut_closed_concrete (α:=α) hΓ hβ
    (show (0:ℝ)∈Set.Icc 0 1 by simp) hT hT.1 hQT hα X (fun _=>0) measurable_const
      (fun _=>by simp) k zero_lt_one 0).1
  have ez : clockIndex k 0=0 := by simp [clockIndex]
  simp only [ez,zero_add,Nat.sub_zero] at e
  have ec := clone_original_cut_cost_not_below_reference β α ρ d k b (by omega)
  change (d:ℝ)*(denominatorSteps β α k+β^2/4*‖ρ‖^2)≤cost at ec
  have mp : numeratorSteps Γ β X α k =
    heatTower (slabMass α k) (fun _=>width β k) (k+1) (printedScalarTerminal Γ β X 1) 0 := by
    unfold numeratorSteps
    rw [printed_terminal_eq]
    rfl
  unfold clonePrimalMarkedScalarReference scalarPrice
  rw [mp]
  have eg := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (Nat.cast_nonneg d)
  change _≤_ at eg
  change (d:ℝ)*heatTower (slabMass α k) (fun _=>width β k) b F 0-cost≤_
  nlinarith only [eg,ec]

end Baseline
end SK
end
end
#print axioms SK.clone_primal_marked_retargeted_pressure
#print axioms SK.clone_primal_marked_group_cut_baseline_upper
