module
public import SKCloneOriginalTrueFiberPressureSmoke
public import SKCloneSupportFiber
public import SKCloneDynamicApproximation
public import SKCloneGroupedThermoOrder

/- BEGIN EXACT SOURCE SKCloneOriginalAllWordFiberNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalFiberEqualitySmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalGroupedFiberLimitSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneActualRetainedFiberCoreSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneContinuationCertificate.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β s : ℝ}

/-- Genuine scalar continuation certificate. Its one kernel is
fixed independently of the bounded measured loop test. -/
def cloneOriginalContinuationCertificate (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (α : Measure ↥Band) (s : ℝ) (L : Kernel ℝ (History 1)) : Prop :=
  ∀ ε>0,∀ᶠ k in atTop,∀ y (B : History 1→ℝ),Measurable B→(∀ p,|B p|≤1)→
    |pull (width β k) (fun j=>slabMass α k (clockIndex k s+j)) (k+1-clockIndex k s)
        (printedScalarTerminal Γ β X 1) (cloneOriginalSingleSpinRead hΓ hβ X 1 B) y-
      (∫ p,B p ∂L y)|<ε

theorem clone_original_continuation_certificate_unique (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (α : Measure ↥Band) (s : ℝ) (L K : Kernel ℝ (History 1))
    [IsMarkovKernel L] [IsMarkovKernel K]
    (hL : cloneOriginalContinuationCertificate hΓ hβ X α s L)
    (hK : cloneOriginalContinuationCertificate hΓ hβ X α s K) : L=K := by
  ext y S hS
  let B : History 1→ℝ := S.indicator 1
  have hb : Measurable B := measurable_const.indicator hS
  have hc (p : History 1) : |B p|≤1 := by unfold B; by_cases hp : p∈S <;> simp [hp]
  let E := fun k=>pull (width β k) (fun j=>slabMass α k (clockIndex k s+j)) (k+1-clockIndex k s)
    (printedScalarTerminal Γ β X 1) (cloneOriginalSingleSpinRead hΓ hβ X 1 B) y
  have lim (K' : Kernel ℝ (History 1)) (h : cloneOriginalContinuationCertificate hΓ hβ X α s K') :
      Tendsto E atTop (𝓝 (∫ p,B p ∂K' y)) := by
    refine Metric.tendsto_nhds.mpr (fun ε he=>?_ )
    filter_upwards [h ε he] with k hk
    rw [Real.dist_eq]
    exact hk y B hb hc
  have e := tendsto_nhds_unique (lim L hL) (lim K hK)
  simp only [B,integral_indicator_one hS] at e
  have := IsMarkovKernel.isProbabilityMeasure (κ:=L) y
  have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
  rw [← ENNReal.ofReal_toReal (measure_ne_top (L y) S),← ENNReal.ofReal_toReal (measure_ne_top (K y) S)]
  exact congrArg ENNReal.ofReal e

end SK
end
end
#print axioms SK.clone_original_continuation_certificate_unique

/- END EXACT SOURCE SKCloneContinuationCertificate.lean -/

/- BEGIN EXACT SOURCE SKCloneSignedRetainedFiber.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction RealInnerProductSpace
namespace SK

variable {n d m : ℕ} {Γ β : ℝ}

def cloneRetainedGroupWindowSigned (r : Fin d ↪ ℕ) (l : Fin m→Fin d)
    (D : Fin d×Fin d→Kern) (ε b θ : ℝ) : Set CloneRetained :=
  {x | ∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε} ∩
    {x | θ*b<θ*(x.2 (cloneGlobalMomentKey r l)).2.val}

theorem clone_retained_group_window_signed_open (r : Fin d ↪ ℕ) (l : Fin m→Fin d)
    (D : Fin d×Fin d→Kern) (ε b θ : ℝ) :
    IsOpen (cloneRetainedGroupWindowSigned r l D ε b θ) := by
  apply IsOpen.inter
  · have e : {x : CloneRetained | ∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε} =
        ⋂ j : Fin d×Fin d,{x : CloneRetained | ‖x.1 (r j.1,r j.2)-D j‖<ε} := by
      ext x; simp
    rw [e]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((((continuous_apply (r j.1,r j.2)).comp
      (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).sub continuous_const).norm) continuous_const
  · exact isOpen_lt continuous_const (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_apply (cloneGlobalMomentKey r l)).comp continuous_snd))))

theorem clone_retained_window_signed_at_original (β : ℝ) (i : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b θ : ℝ) :
    (cloneRetainedActual β i) ⁻¹' cloneRetainedGroupWindowSigned r l D ε b θ =
    (fun p : ℕ→History n=>fun j=>p (r j)) ⁻¹'
      (cloneExactGroupWindow β D ε ∩ {p : Fin d→History n | θ*b<θ*clone_original_actual_empirical_moment β l p}) :=
  rfl

/-- Exact retained open-set probability as an annealed constrained
physical original overlap and mixed-moment event. No preconditioned
or independently resampled side is used. -/
theorem clone_retained_window_signed_measure (hΓ : 0≤Γ) (hβ : 0<β) (i : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b θ : ℝ) :
    (cloneRetainedLaw hΓ hβ 0 0 i : Measure CloneRetained) (cloneRetainedGroupWindowSigned r l D ε b θ) =
      ∫⁻ g : Sample n, Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History n |
          θ*b<θ*clone_original_actual_empirical_moment β l p}) ∂disorder n := by
  let U := cloneRetainedGroupWindowSigned r l D ε b θ
  let E := cloneExactGroupWindow (n:=n) β D ε ∩ {p : Fin d→History n |
      θ*b<θ*clone_original_actual_empirical_moment β l p}
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ 0 0
  have hU := (clone_retained_group_window_signed_open r l D ε b θ).measurableSet
  have hE : MeasurableSet E := (clone_exact_group_window_meas β D ε).inter
    (measurableSet_lt measurable_const (measurable_const.mul (clone_empirical_moment_meas β l)))
  have hM : Measurable (fun p : ℕ→History n=>fun j=>p (r j)) :=
    measurable_pi_lambda _ (fun j=>measurable_pi_apply (r j))
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) U=_
  rw [Measure.map_apply (clone_retained_actual_meas β i) hU,Measure.bind_apply
    ((clone_retained_actual_meas β i) hU) κ.aemeasurable]
  apply lintegral_congr
  intro g
  change cloneOriginalInfinite Γ β 0 0 g ((cloneRetainedActual β i) ⁻¹' U)= _
  rw [clone_retained_window_signed_at_original β i r l D ε b θ,← Measure.map_apply hM hE,
    clone_actual_finite_replica_map hΓ hβ 0 0 r g,clone_marked_zero_exact hΓ hβ g]

/-- Portmanteau converts a vanishing sequence of exact original
finite annealed event probabilities into an exclusion on the
closed support of the common retained law, whenever that event
is an open neighborhood of the point in question. -/
theorem clone_retained_support_fiber_signed_of_tail (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b θ : ℝ)
    (hTail : Tendsto (fun k=>
      ∫⁻ g : Sample (N k), Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History (N k) |
          θ*b<θ*clone_original_actual_empirical_moment β l p}) ∂disorder (N k)) atTop (𝓝 0)) :
    ∀ x∈(ρ : Measure CloneRetained).support,
      (∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε) →
      θ*(x.2 (cloneGlobalMomentKey r l)).2.val≤θ*b := by
  let U := cloneRetainedGroupWindowSigned r l D ε b θ
  have hU := clone_retained_group_window_signed_open r l D ε b θ
  have hT : Tendsto (fun k=>(cloneRetainedLaw hΓ hβ 0 0 (i k) : Measure CloneRetained) U)
      atTop (𝓝 0) := by
    exact hTail.congr (fun k=>(clone_retained_window_signed_measure hΓ hβ (i k) r l D ε b θ).symm)
  have hM := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hU
  rw [hT.liminf_eq] at hM
  have hz : (ρ : Measure CloneRetained) U=0 := nonpos_iff_eq_zero.mp hM
  intro x hx hD
  by_contra! hb
  have hxU : x∈U := ⟨hD,hb⟩
  exact (ne_of_gt ((Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU))) hz

end SK
end
end
#print axioms SK.clone_retained_support_fiber_signed_of_tail

/- END EXACT SOURCE SKCloneSignedRetainedFiber.lean -/

/- BEGIN EXACT SOURCE SKCloneActualGroupedCutLimit.lean -/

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
theorem clone_original_actual_grouped_cut_limit {I : Type} [Fintype I]
    (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (hs : s∈Ico (0:ℝ) 1)
    (hT : T∈Ico (0:ℝ) 1) (hST : s≤T) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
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
    (clone_original_scalar_cut_concrete hΓ hβ ⟨hs.1,hs.2.le⟩ hT hST hQT hα X (B i) (hB i) (hc i) k hθ y).2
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
    exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun i _=>h i)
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
    have E := (clone_original_scalar_cut_concrete hΓ hβ ⟨hs.1,hs.2.le⟩ hT hST hQT hα X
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
#print axioms SK.clone_original_actual_grouped_cut_limit

/- END EXACT SOURCE SKCloneActualGroupedCutLimit.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalSignedTailLimit.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ} {W : Type} [Fintype W] {Γ β θ ε b η τ : ℝ}

/-- The physical signed event vanishes along the chosen sizes,
allowing some exactly null original free-prior constraint
volumes. The expected pressure agreement is used only after
taking the original Gibbs normalization at each sample. -/
theorem clone_original_signed_tail_of_eventual_quenched_gap
    (hΓ : 0≤Γ) (hβ : 0<β) (hη : 0<η) (hτ : 0<τ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (r : W→Fin d) (D : Fin d×Fin d→Kern)
    (hGap : ∀ᶠ k in atTop,
      cloneFreeGroup (N k) (Fin d) Γ β (cloneExactGroupWindow β D ε)≠0 →
      (∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder (N k)) -
        (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g 0 ∂disorder (N k))-θ*b+((d:ℝ)+1)*τ≤-η) :
    Tendsto (fun k=>
      ∫⁻ g : Sample (N k),Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β)
         (cloneExactGroupWindow β D ε ∩ {p : Fin d→History (N k) |
           θ*b<θ*clone_original_actual_empirical_moment β r p}) ∂disorder (N k)) atTop (𝓝 0) := by
  let E (n : ℕ) := cloneExactGroupWindow (n:=n) β D ε
  let U (n : ℕ) := {p : Fin d→History n | θ*b<θ*clone_original_actual_empirical_moment β r p}
  let L (n : ℕ) (g : Sample n) := Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β) (E n∩U n)
  let Q (k : ℕ) := ∫⁻ g,L (N k) g ∂disorder (N k)
  have hU (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_lt measurable_const (measurable_const.mul (clone_empirical_moment_meas β r))
  have hSign (n : ℕ) (p : Fin d→History n) (hp : p∈U n) :
      θ*b≤θ*clone_original_actual_empirical_moment β r p := (show θ*b<θ*clone_original_actual_empirical_moment β r p from hp).le
  let B := fun k=>Real.exp (-(N k:ℝ)*η)+((d:ℝ)^2+1)*β^2/(N k:ℝ)/τ^2
  have hCap : ∀ᶠ k in atTop,Q k≤ENNReal.ofReal (B k) := by
    filter_upwards [hN.eventually_ge_atTop 1,hGap] with k hk hg
    have hn : 0<N k := hk
    by_cases hz : cloneFreeGroup (N k) (Fin d) Γ β (E (N k))=0
    · have zz (g : Sample (N k)) :
          Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β) (E (N k)∩U (N k))=0 :=
        measure_mono_null inter_subset_left (clone_restricted_actual_null hΓ hβ g hz)
      show Q k≤_
      simp only [Q,L,zz,lintegral_zero,zero_le]
    have hBound := clone_original_signed_annealed_fiber_tail (θ:=θ) hΓ hβ hn r D ε b η hτ hz
      (hU (N k)) (hSign (N k))
    simp only [Fintype.card_fin] at hBound
    have e := hBound (hg hz)
    let J := fun g : Sample (N k)=>(L (N k) g).toReal
    have hMeas : Measurable J := by
      have h := clone_site_actual_product_measure_meas (R:=Fin d) (n:=N k) hΓ hβ 0 0
      have he : MeasurableSet (E (N k)∩U (N k)) :=
        (clone_exact_group_window_meas β D ε).inter (hU (N k))
      unfold J L
      simp_rw [← clone_marked_zero_exact hΓ hβ]
      exact ((Measure.measurable_coe he).comp h).ennreal_toReal
    have hj (g : Sample (N k)) : L (N k) g≤1 := by
      have hV := gibbs_probability (energy g) hΓ hβ.le
      have hV' : ∀ _ : Fin d,IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := fun _=>hV
      unfold L
      exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
    have Jint : Integrable J (disorder (N k)) :=
      (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun g=>by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_toReal ((hj g).trans_lt ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr (hj g)))
    have Lof (g : Sample (N k)) : ENNReal.ofReal (J g)=L (N k) g :=
      ENNReal.ofReal_toReal ((hj g).trans_lt ENNReal.one_lt_top).ne
    have H := ofReal_integral_eq_lintegral_ofReal Jint (ae_of_all _ (fun _=>ENNReal.toReal_nonneg))
    simp_rw [Lof] at H
    change (∫ g,J g ∂disorder (N k))≤B k at e
    change Q k≤_
    exact H.symm.trans_le (ENNReal.ofReal_le_ofReal e)
  have hReal : Tendsto (fun k=>(N k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hExp : Tendsto (fun k=>Real.exp (-(N k:ℝ)*η)) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_atBot.comp (hReal.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    exact e.congr (fun k=>by
      change Real.exp (-η*(N k:ℝ))=Real.exp (-(N k:ℝ)*η)
      congr 1
      ring)
  have hInv := tendsto_inv_atTop_zero.comp hReal
  have hOther := ((hInv.const_mul (((d:ℝ)^2+1)*β^2)).div_const (τ^2))
  simp only [mul_zero,zero_div] at hOther
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B,div_eq_mul_inv,zero_add,Function.comp_apply] using hExp.add hOther
  have hLim := (ENNReal.continuous_ofReal.tendsto 0).comp hB
  rw [ENNReal.ofReal_zero] at hLim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun _=>zero_le)) hCap

end SK
end
end
#print axioms SK.clone_original_signed_tail_of_eventual_quenched_gap

/- END EXACT SOURCE SKCloneOriginalSignedTailLimit.lean -/

/- END EXACT SOURCE SKCloneActualRetainedFiberCoreSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalGroupBaselineLimit.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- After primary thermodynamic limit the genuine group zero-test
scalar price has the correct one-sided approach to d times the
same original pressure. No continuum optimizer is replaced. -/
theorem clone_original_group_cut_baseline_upper (hΓ : 0≤Γ) (hβ : 0<β)
    (hT : T∈Ico (0:ℝ) 1) (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q)
    (d k : ℕ) (ρ : Kern) :
    let X := (β^2/2) • ρ
    let b := clockIndex k T
    let F := printedScalarTerminal Γ β X (level k b)
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+
      ‖ρ‖^2-level k b^2)
    (d:ℝ)*heatTower (slabMass α k) (fun _=>width β k) b F 0-cost≤
      cloneOriginalScalarGroupReference Γ β d ρ α k+(d:ℝ)*2*heatModulus (width β k) := by
  intro X b F cost
  have hb := inner_index k hT
  have e := (clone_original_scalar_cut_concrete (α:=α) hΓ hβ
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

/-- True finite-rank projection error can be prescribed before
the volume and without changing the original diagonal target. -/
theorem clone_original_prevolume_center_approx {β T : ℝ}
    (hβ : 0<β) (ρ : Kern) {ε : ℝ} (he : 0<ε) :
    ∃ (p : ℕ) (u : Fin p→ClockVector),
      ‖ρ-cloneFiniteTerminalCenter hβ T u (ρ-T • probeMark hβ 0)‖<ε := by
  obtain ⟨p,u,_,_,hu⟩ := clone_dynamic_clock_strong_approx (ρ-T • probeMark hβ 0) he
  refine ⟨p,u,?_⟩
  rw [cloneFiniteTerminalCenter,sub_add_eq_sub_sub]
  exact hu

end SK
end
end
#print axioms SK.clone_original_group_cut_baseline_upper
#print axioms SK.clone_original_prevolume_center_approx

/- END EXACT SOURCE SKCloneOriginalGroupBaselineLimit.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalRetainedPressureLimit.lean -/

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
theorem clone_original_retained_pressure_limit
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Ico (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1) (hsT : s≤T)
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
  have ha := tracks_floor (r:=fun _=>s) (fun _=>⟨hs.1,hs.2.le⟩) tendsto_const_nhds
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
  have hma := clone_original_floor_mesh_geometry ⟨hs.1,hs.2.le⟩ hT hsT k
  have hbase := clone_original_group_cut_baseline_upper (α:=α) hΓ hβ hT hqT hα d k ρ
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hp
  have hn':0<n := hn
  have f := clone_original_retargeted_pressure (θ:=θ) hΓ hβ hn' hd hE k (b k) (a k)
    hma.1 hma.2.2.2.1 ρ hρ (u k) word α hp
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
#print axioms SK.clone_original_retained_pressure_limit

/- END EXACT SOURCE SKCloneOriginalRetainedPressureLimit.lean -/

/- END EXACT SOURCE SKCloneOriginalGroupedFiberLimitSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalRetainedFiberEquality.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {d m : ℕ}

/-- Exact original R102 group fiber identity for a fixed genuine
stationary center/contact and the physically realizable common
split below the endpoint. The law is the actual Pass12 one-site
kernel mixed over the very same forward split marginal. The
support tested here is the original, unmarked physical retained
law, not separately conditioned cumulants or resampled clones. -/
theorem clone_original_retained_fiber_monomial_identity
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Ico (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1) (hsT : s≤T)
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
  obtain ⟨L,hL,hCert,hPred⟩ := clone_original_actual_grouped_cut_limit (α:=α) hΓ hβ X hs hT hsT hqT hα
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
  have hGood := clone_original_retained_pressure_limit (α:=α) hΓ hβ hd hs hT hsT hqT hα hα0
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
#print axioms SK.clone_original_retained_fiber_monomial_identity

/- END EXACT SOURCE SKCloneOriginalRetainedFiberEquality.lean -/

/- END EXACT SOURCE SKCloneOriginalFiberEqualitySmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalAllWordsFiber.lean -/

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
theorem clone_original_retained_fiber_all_words
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Ico (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1) (hsT : s≤T)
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
  obtain ⟨L,hL,hE⟩ := clone_original_actual_continuation_grid (α:=α) hΓ hβ X hs
  have hCert : cloneOriginalContinuationCertificate hΓ hβ X α s L := hE
  refine ⟨L,hL,hCert,fun m r word x hx hD=>?_⟩
  obtain ⟨K,hK,hCert',hEq⟩ := clone_original_retained_fiber_monomial_identity hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν r word hη
  have e := clone_original_continuation_certificate_unique hΓ hβ X α s L K hCert hCert'
  rw [e]
  exact hEq x hx hD

end SK
end
end
#print axioms SK.clone_original_retained_fiber_all_words

/- END EXACT SOURCE SKCloneOriginalAllWordsFiber.lean -/

/- END EXACT SOURCE SKCloneOriginalAllWordFiberNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalAllArityFiber.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- One actual original physical continuation kernel is fixed
simultaneously for all tested group arities and all moment words. -/
theorem clone_original_retained_fiber_all_arities
    (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : s∈Ico (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1) (hsT : s≤T)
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
  obtain ⟨L,hL,hC⟩ := clone_original_actual_continuation_grid (α:=α) hΓ hβ X hs
  have hCert : cloneOriginalContinuationCertificate hΓ hβ X α s L := hC
  refine ⟨L,hL,hCert,fun d hd m r word x hx hD=>?_⟩
  obtain ⟨K,hK,hCert',hEq⟩ := clone_original_retained_fiber_all_words hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N hN i hν hη
  have eq := clone_original_continuation_certificate_unique hΓ hβ X α s L K hCert hCert'
  rw [eq]
  exact hEq m r word x hx hD

end SK
end
end
#print axioms SK.clone_original_retained_fiber_all_arities

/- END EXACT SOURCE SKCloneOriginalAllArityFiber.lean -/
