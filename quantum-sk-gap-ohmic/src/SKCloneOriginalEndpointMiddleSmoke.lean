module
public import SKCloneOriginalTrueFiberPressureSmoke
public import SKCloneOriginalEndpointCoreSmoke
public import SKCloneOriginalAllArityFiberNativeSmoke
public import SKCloneDynamicApproximation

/- BEGIN EXACT SOURCE SKCloneActualGroupedCutClosedTop.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- The actual regular-cut clone prediction converges to the
same-bias continuum product prediction. Both the finite prefix
and suffix keep their original Gaussian normalization; sending
the cutoff to the cap does not silently erase observations. -/
theorem clone_original_actual_grouped_cut_limit_closed_top {I : Type} [Fintype I]
    (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (hs : s∈Ico (0:ℝ) 1)
    (hT : T∈Icc (0:ℝ) 1) (hST : s≤T) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
    (B : I→History 1→ℝ) (hB : ∀ i,Measurable (B i)) (hc : ∀ i p,|B i p|≤1)
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ X α η) :
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ X α s L ∧
      Tendsto (fun k=>
        let a := clockIndex k s
        let b := clockIndex k T
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let F := printedScalarTerminal Γ β X (level k b)
        pull r w a (heatTower w' (fun _=>r) (b-a) F)
          (fun y=>∏ i,pull r w' (b-a) F (cloneOriginalSingleSpinRead hΓ hβ X (level k b) (B i)) y) 0)
        atTop (𝓝 (∫ y,∏ i,(∫ p,B i p ∂L y) ∂(η s).toMeasure)) := by
  let a := fun k=>clockIndex k s
  let b := fun k=>clockIndex k T
  let w := fun k=>slabMass α k
  let w' := fun k j=>w k (a k+j)
  let r := width β
  let F := printedScalarTerminal Γ β X
  let CA := fun k=>heatTower (w' k) (fun _=>r k) (b k-a k) (F (level k (b k)))
  let FA := fun k=>trailing Γ β X α k (a k)
  let G := fun i q=>cloneOriginalSingleSpinRead hΓ hβ X q (B i)
  let Cg := fun i k=>pull (r k) (w' k) (b k-a k) (F (level k (b k))) (G i (level k (b k)))
  let Fg := fun i k=>pull (r k) (w' k) (k+1-a k) (F 1) (G i 1)
  let CgP := fun k y=>∏ i,Cg i k y
  let FgP := fun k y=>∏ i,Fg i k y
  let Cn := fun k=>pull (r k) (w k) (a k) (CA k) (CgP k) 0
  let Fn := fun k=>pull (r k) (w k) (a k) (FA k) (FgP k) 0
  obtain ⟨L,hL,hAll⟩ := clone_original_actual_continuation_grid (α:=α) hΓ hβ X hs
  let P := fun i y=>∫ p,B i p ∂L y
  have hP (i : I) : TendstoUniformly (Fg i) (P i) atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun ε he=>?_ )
    filter_upwards [hAll ε he] with n hn y
    rw [Real.dist_eq,abs_sub_comm]
    exact hn y (B i) (hB i) (hc i)
  have e (i : I) (k : ℕ) {θ : ℝ} (hθ : 0<θ) (y : ℝ) :
      |Fg i k y-Cg i k y|≤(4*heatModulus (r k)+θ^2/2)/θ :=
    (clone_original_scalar_cut_closed_concrete hΓ hβ ⟨hs.1,hs.2.le⟩ hT hST hQT hα X (B i) (hB i) (hc i) k hθ y).2
  have hPC (i : I) : TendstoUniformly (Cg i) (P i) atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun ε he=>?_ )
    let θ := ε/4
    let τ := ε*θ/32
    have hθ : 0<θ := by positivity
    have hτ : 0<τ := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp (hP i) (ε/2) (half_pos he),
      (modulus_vanish β).eventually (gt_mem_nhds hτ)] with k hk hw y
    have G₁ := hk y
    rw [Real.dist_eq] at G₁ ⊢
    have g₀ := e i k hθ y
    have g₁ : (4*heatModulus (r k)+θ^2/2)/θ<ε/2 := by
      apply (div_lt_iff₀ hθ).mpr
      dsimp only [τ,θ] at hw ⊢
      change 2*heatModulus (r k)<ε*(ε/4)/32 at hw
      nlinarith only [hw,sq_pos_of_pos he]
    exact (abs_sub_le _ (Fg i k y) _).trans_lt ((add_lt_add G₁ (g₀.trans_lt g₁)).trans_eq (add_halves ε))
  have hF (z : ℝ) : controlledLog |F z 0| (F z) := by
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X z y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X z y
  have gT (i : I) (q : ℝ) := clone_original_single_spin_read_tame hΓ hβ X q (hB i) (hc i)
  have cCap (i : I) (k : ℕ) (y : ℝ) : |Cg i k y|≤1 :=
    clone_scalar_pull_unit_bound (hF _) (gT i _).1 (gT i _).2 _ (fun _=>measureReal_nonneg) _ _ y
  have fCap (i : I) (k : ℕ) (y : ℝ) : |Fg i k y|≤1 :=
    clone_scalar_pull_unit_bound (hF _) (gT i _).1 (gT i _).2 _ (fun _=>measureReal_nonneg) _ _ y
  have pCap (i : I) (y : ℝ) : |P i y|≤1 :=
    le_of_tendsto ((hP i).tendsto_at y).abs (Eventually.of_forall fun k=>fCap i k y)
  have nCap (f : I→ℝ) (h : ∀ i,|f i|≤1) : |∏ i,f i|≤1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>h i)
  have cT (k : ℕ) : Tame (CgP k) :=
    ⟨Finset.measurable_fun_prod _ fun i _=>
      (clone_scalar_pull_tame (hF _) (gT i _).1 _ (fun _=>measureReal_nonneg) _ _).1,
      1,fun y=>nCap _ (fun i=>cCap i k y)⟩
  have fT (k : ℕ) : Tame (FgP k) :=
    ⟨Finset.measurable_fun_prod _ fun i _=>
      (clone_scalar_pull_tame (hF _) (gT i _).1 _ (fun _=>measureReal_nonneg) _ _).1,
      1,fun y=>nCap _ (fun i=>fCap i k y)⟩
  have fB (k : ℕ) (y : ℝ) : |FgP k y|≤1 := nCap _ (fun i=>fCap i k y)
  have hPrice (k : ℕ) (y : ℝ) : |CA k y-FA k y|≤2*heatModulus (r k) := by
    have E := (clone_original_scalar_cut_closed_concrete hΓ hβ ⟨hs.1,hs.2.le⟩ hT hST hQT hα X
      (fun _=>0) measurable_const (fun _=>by simp) k zero_lt_one y).1
    change |heatTower (w' k) (fun _=>r k) (k+1-a k) (F 1) y-CA k y|≤_ at E
    rw [abs_sub_comm]
    unfold FA trailing suffix
    have ew : (fun j=>slabMass α k (j+a k))=w' k := by funext j; unfold w' w; rw [Nat.add_comm]
    rw [ew,printed_terminal_eq]
    exact E
  let Q := fun y=>∏ i,P i y
  have eF : TendstoUniformly FgP Q atTop := clone_unit_group_products_uniform fCap pCap hP
  have eC : TendstoUniformly CgP Q atTop := clone_unit_group_products_uniform cCap pCap hPC
  have hDiff : Tendsto (fun k=>Cn k-Fn k) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε he=>?_ )
    let θ := ε/4
    let τ := ε*θ/32
    have hθ : 0<θ := by positivity
    have hτ : 0<τ := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp eF (ε/4) (by positivity),
      Metric.tendstoUniformly_iff.mp eC (ε/4) (by positivity),
      (modulus_vanish β).eventually (gt_mem_nhds hτ)] with k hf hcc hm
    have hRead (y : ℝ) : |CgP k y-FgP k y|≤ε/2 := by
      have e₁ := hf y
      have e₂ := hcc y
      rw [Real.dist_eq,abs_sub_comm (Q y)] at e₂
      rw [Real.dist_eq] at e₁
      linarith only [(abs_sub_le (CgP k y) (Q y) (FgP k y)),e₁,e₂]
    obtain ⟨C₀,hC₀⟩ := heat_tree_control (w:=w' k) (b k-a k) (fun _=>r k) (hF _) (fun _=>measureReal_nonneg)
    obtain ⟨C₁,hC₁⟩ := trailing_control (α:=α) hΓ hβ X k (a k)
    have e := clone_common_split_read_stable hC₀ hC₁ (hPrice k) (cT k) (fT k) (fB k)
      hRead hθ (w k) (fun j=>slab_unit (α:=α) k j) (r k) (a k)
    have h' : (2*(2*heatModulus (r k))+θ^2/2)/θ<ε/2 := by
      apply (div_lt_iff₀ hθ).mpr
      dsimp only [τ,θ] at hm ⊢
      change 2*heatModulus (r k)<ε*(ε/4)/32 at hm
      nlinarith only [hm,sq_pos_of_pos he]
    change dist (Cn k-Fn k) 0<ε
    rw [Real.dist_eq,sub_zero]
    exact e.trans_lt ((add_lt_add_of_le_of_lt le_rfl h').trans_eq (add_halves ε))
  have hTrack := tracks_floor (r:=fun _=>s) (fun _=>⟨hs.1,hs.2.le⟩) tendsto_const_nhds
  have hmarg : Tendsto (fun k=>forwardGrid hΓ hβ X α k (a k)) atTop (𝓝 (η s)) := by
    apply hη
    rwa [clamp_own ⟨hs.1,hs.2.le⟩]
  have hLengt := clone_original_floor_suffix_length hs
  have haK (k : ℕ) : a k≤k := by
    change clockIndex k s≤k
    have h := inner_index k hs
    omega
  have := free_prob hΓ hβ 1
  obtain ⟨C,hC⟩ := (local_tilt_tame β X 1).2
  have eLim := clone_actual_grouped_full_product_limit (μ:=freeLoops 1 Γ β) (β:=β) (α:=α)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hC
    B hB hc (β^2*1) hTrack.2 hLengt hmarg
  obtain ⟨P',_,_,hP',hJ⟩ := eLim
  have eq (i : I) (k : ℕ) : Fg i k=cloneActualFullSuffixRead β α (F 1) (G i 1) (level k (a k)) (k-a k) :=
    clone_original_full_suffix_read_grid hβ (F 1) (G i 1) k (a k) (haK k)
  have ep (i : I) : P' i=P i := by
    funext y
    exact tendsto_nhds_unique (((hP' i).tendsto_at y).congr'
      (Eventually.of_forall (fun k=>congrFun (eq i k).symm y))) ((hP i).tendsto_at y)
  change Tendsto (fun k=>∫ y,∏ i,cloneActualFullSuffixRead β α (F 1) (G i 1)
    (level k (a k)) (k-a k) y ∂(forwardGrid hΓ hβ X α k (a k)).toMeasure)
    atTop (𝓝 (∫ y,∏ i,P' i y ∂(η s).toMeasure)) at hJ
  simp_rw [← eq,ep] at hJ
  have hFn : Tendsto Fn atTop (𝓝 (∫ y,Q y ∂(η s).toMeasure)) := by
    exact hJ.congr' (Eventually.of_forall (fun k=>
      (clone_original_full_prefix_bias hΓ hβ X k (a k) (fT k)).symm))
  have f := hDiff.add hFn
  change Tendsto (fun k=>Cn k-Fn k+Fn k) atTop (𝓝 (0+(∫ y,Q y ∂(η s).toMeasure))) at f
  exact ⟨L,hL,hAll,by simpa only [sub_add_cancel,zero_add] using f⟩

end SK
end
end
#print axioms SK.clone_original_actual_grouped_cut_limit_closed_top

/- END EXACT SOURCE SKCloneActualGroupedCutClosedTop.lean -/

/- BEGIN EXACT SOURCE SKCloneActualGroupedCutClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

theorem clone_original_actual_grouped_cut_limit_closed {I : Type} [Fintype I]
    (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (hs : s∈Icc (0:ℝ) 1)
    (hT : T∈Icc (0:ℝ) 1) (hST : s≤T) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
    (B : I→History 1→ℝ) (hB : ∀ i,Measurable (B i)) (hc : ∀ i p,|B i p|≤1)
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ X α η) :
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ X α s L ∧
      Tendsto (fun k=>
        let a := clockIndex k s
        let b := clockIndex k T
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let F := printedScalarTerminal Γ β X (level k b)
        pull r w a (heatTower w' (fun _=>r) (b-a) F)
          (fun y=>∏ i,pull r w' (b-a) F (cloneOriginalSingleSpinRead hΓ hβ X (level k b) (B i)) y) 0)
        atTop (𝓝 (∫ y,∏ i,(∫ p,B i p ∂L y) ∂(η s).toMeasure)) := by
  rcases hs.2.eq_or_lt with hs'|hs'
  · have ht' : T=1 := le_antisymm hT.2 (hs'.symm.le.trans hST)
    subst s
    subst T
    exact clone_original_grouped_at_full_endpoint hΓ hβ X B hB hc hη
  · exact clone_original_actual_grouped_cut_limit_closed_top hΓ hβ X ⟨hs.1,hs'⟩ hT hST hQT hα B hB hc hη

end SK
end
end
#print axioms SK.clone_original_actual_grouped_cut_limit_closed

/- END EXACT SOURCE SKCloneActualGroupedCutClosed.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalGroupBaselineClosed.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- After primary thermodynamic limit the genuine group zero-test
scalar price has the correct one-sided approach to d times the
same original pressure. No continuum optimizer is replaced. -/
theorem clone_original_group_cut_baseline_upper_closed (hΓ : 0≤Γ) (hβ : 0<β)
    (hT : T∈Icc (0:ℝ) 1) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
    (d k : ℕ) (ρ : Kern) :
    let X := (β^2/2) • ρ
    let b := clockIndex k T
    let F := printedScalarTerminal Γ β X (level k b)
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+
      ‖ρ‖^2-level k b^2)
    (d:ℝ)*heatTower (slabMass α k) (fun _=>width β k) b F 0-cost≤
      cloneOriginalScalarGroupReference Γ β d ρ α k+(d:ℝ)*2*heatModulus (width β k) := by
  intro X b F cost
  have hb := (left_index k hT).1
  have e := (clone_original_scalar_cut_closed_concrete (α:=α) hΓ hβ
    (show (0:ℝ)∈Icc 0 1 by simp) hT hT.1 hQT hα X (fun _=>0) measurable_const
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
  unfold cloneOriginalScalarGroupReference scalarPrice
  rw [mp]
  have eg := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (Nat.cast_nonneg d)
  change _≤_ at eg
  change (d:ℝ)*heatTower (slabMass α k) (fun _=>width β k) b F 0-cost≤_
  nlinarith only [eg,ec]

end SK
end
end
#print axioms SK.clone_original_group_cut_baseline_upper_closed

/- END EXACT SOURCE SKCloneOriginalGroupBaselineClosed.lean -/
