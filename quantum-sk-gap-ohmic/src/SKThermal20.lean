module

public import SKCloneActualSiteExchange
public import SKCloneMarkedPriceAndLikelihoodShift
public import SKClonePrimalMarkedSampledCap
public import SKCloneRetainedStatic
public import SKDProduct
public import SKDProject
public import SKJDirecting
public import SKJPanels
public import SKR102ActualMarkedAnnealedError
public import SKR102ActualMarkedFixedSizeLimit
public import SKR102EventFloorCompactness
public import SKR102MarkedActualCommonField
public import SKR102MarkedDeletedCompare
public import SKR102MarkedGaussianBatchJoin
public import SKR102MarkedGaussianFieldWeight
public import SKSigned19

@[expose] public section


/- SKR102MarkedBareTightness.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

theorem r102_marked_bare_compact (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) (d : ℕ) :
    IsCompact (closure (Set.range (fun k=>r102MarkedBarePanelLaw hg hb K (M k) d))) := by
  let D := fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))
  let V := fun k=>(D k).map (markedProjection d)
  have t : Tendsto V atTop (𝓝 (ρ.map (markedProjection d))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous D ρ hρ (marked_proj_cont d)
  have hV : IsCompact (closure (Set.range V)) :=
    t.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  refine r102_compact_range_of_real_event_floor _ V (r102MarkedBarePanelLaw hg hb K 0 d)
    (fun k=>0<M k) (Real.exp_pos (-rowBudget d β)) hV ?_ ?_
  · intro k hk
    exact congrArg (fun n=>r102MarkedBarePanelLaw hg hb K n d) (Nat.eq_zero_of_not_pos hk)
  · intro k hk U hU
    calc
      Real.exp (-rowBudget d β)*(r102MarkedBarePanelLaw hg hb K (M k) d).toMeasure.real U ≤
          (D k).toMeasure.real (markedProjection d ⁻¹' U) :=
        r102_marked_bare_event_lower hg hb hk K hU
      _ = (V k).toMeasure.real U := by
        change ((D k).toMeasure (markedProjection d ⁻¹' U)).toReal =
          (((D k).toMeasure.map (markedProjection d)) U).toReal
        rw [Measure.map_apply (marked_proj_cont d).measurable hU]


end SK
end

/- SKR102MarkedPanelProjectivity.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

set_option maxHeartbeats 700000
variable {Γ β : ℝ} {d m : ℕ} {M : ℕ→ℕ} {Λ : JointPanels}

theorem r102_marked_restrict_before (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (n : ℕ) (r : Fin d ↪ Fin m) :
    (r102MarkedBeforePanelLaw hg hb K n m).toMeasure.map (restrictPanel r) = (r102MarkedBeforePanelLaw hg hb K n d).toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have f := weight_tame F
  have e := (restrict_cont r).measurable
  rw [integral_map e.aemeasurable F.continuous.aestronglyMeasurable,
    r102_marked_before_read hg hb K n (pair_tame f e),r102_marked_before_read hg hb K n f]
  apply integral_congr_ae
  filter_upwards with J
  let : IsProbabilityMeasure (clonePrimalMarkedDeleted Γ β K J) :=
    r102_marked_deleted_probability hg hb K J
  have hr : Measurable (fun x : Fin m→History n=>fun i : Fin d=>x (r i)) :=
    Measurable.of_eval (fun i=>measurable_pi_apply (r i))
  have h : Measurable (clone_original_full_overlap_panel (n:=n) (R:=Fin d) β) :=
    Measurable.of_eval fun _ => clone_panel_full_meas ..
  rw [← restrict_samples (clonePrimalMarkedDeleted Γ β K J) r,integral_map
    (f:=fun p => F (clone_original_full_overlap_panel β p))
    hr.aemeasurable (f.1.comp h).aestronglyMeasurable]
  rfl

theorem r102_marked_joint_project (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d))) (r : Fin d ↪ Fin m) :
    (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure := by
  let D := fun k=>r102MarkedBeforePanelLaw hg hb K (M k) m
  let D' := fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d
  let P := fun (ν : ProbabilityMeasure (PinPanel m))=>
    ν.map (restrictPanel r)
  have a : Tendsto (fun k=>P (D k)) atTop (𝓝 (P (Λ m))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous D (Λ m) (p m) (restrict_cont r)
  have eq (k : ℕ) : P (D k)=D' k :=
    Subtype.ext (r102_marked_restrict_before hg hb K (M k) r)
  have b : Tendsto D' atTop (𝓝 (P (Λ m))) := a.congr eq
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique b (p d))


end SK
end

/- SKR102MarkedDeletedCompact.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d : ℕ}
variable {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

theorem r102_marked_common_bare_subsequence (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ→ℕ) (Λ : JointPanels),StrictMono φ ∧
      ∀ d,Tendsto (fun k=>r102MarkedBarePanelLaw hg hb K (M (φ k)) d) atTop (𝓝 (Λ d)) := by
  let f (k d : ℕ) := r102MarkedBarePanelLaw hg hb K (M k) d
  let S (d : ℕ) : Set (ProbabilityMeasure (PinPanel d)) :=
    closure (Set.range (fun k=>f k d))
  have hS : IsCompact (Set.univ.pi S) :=
    isCompact_univ_pi (fun d=>r102_marked_bare_compact hg hb K hρ d)
  have hmem (k : ℕ) : f k∈Set.univ.pi S :=
    fun d _=>subset_closure (Set.mem_range_self k)
  obtain ⟨Λ,_,φ,h,t⟩ := hS.tendsto_subseq (x:=f) hmem
  exact ⟨φ,Λ,h,tendsto_pi_nhds.mp t⟩

theorem r102_marked_project_bath (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (J : Sample n) (d : ℕ) :
    (r102MarkedBathSample Γ β K J d).map (fun z i=>(z i).1) =
      iidPaths (clonePrimalMarkedDeleted Γ β K J) d := by
  have := r102_marked_ring_probability hg hb K
  have := r102_marked_deleted_probability hg hb K J
  have := r102_marked_before_probability hg hb K J
  have w : (r102MarkedBeforePair Γ β K J).map Prod.fst = clonePrimalMarkedDeleted Γ β K J := by
    simp [r102MarkedBeforePair,Measure.map_fst_prod]
  have (_ : Fin d) : SigmaFinite ((r102MarkedBeforePair Γ β K J).map Prod.fst) := by
    rw [w];infer_instance
  unfold r102MarkedBathSample iidPaths
  rw [Measure.pi_map_pi (f:=fun _ : Fin d=>Prod.fst) (fun _=>measurable_fst.aemeasurable)]
  simp only [w]

theorem r102_marked_before_integral_as_coupled (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ)
    {F : PinPanel d→ℝ} (b : Tame F) :
    (∫ A,F A ∂(r102MarkedBeforePanelLaw hg hb K n d).toMeasure) =
      ∫ z,F (beforePanel β n d z) ∂r102MarkedBathTuple hg hb K n d := by
  rw [r102_marked_before_read hg hb K n b,r102MarkedBathTuple,
    Measure.integral_compProd (tame_int (pair_tame b (before_panel_meas β n d)))]
  apply integral_congr_ae
  filter_upwards with J
  have q : Measurable (clone_original_full_overlap_panel (n:=n) (R:=Fin d) β) :=
    Measurable.of_eval fun _=>clone_panel_full_meas ..
  rw [←r102_marked_project_bath hg hb K J d,integral_map
    (f:=fun p=>F (clone_original_full_overlap_panel β p))
    (show Measurable (fun z : Fin d→Duo n 1=>fun i=>(z i).1) by fun_prop).aemeasurable
    (b.1.comp q).aestronglyMeasurable]
  rfl

theorem r102_marked_bare_lipschitz (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern)
    (F : PinPanel d→ᵇ ℝ) {L : ℝ≥0} (e : LipschitzWith L F) :
    ‖(∫ A,F A ∂(r102MarkedBeforePanelLaw hg hb K n d).toMeasure) -
        ∫ A,F A ∂(r102MarkedBarePanelLaw hg hb K n d).toMeasure‖ ≤
      L*(2*addedFraction n) := by
  have b := before_panel_meas β n d
  have c := bare_panel_meas β n d
  rw [r102_marked_before_integral_as_coupled hg hb K n d (weight_tame F),
    r102MarkedBarePanelLaw,measuredPush,ProbabilityMeasure.coe_mk,
    integral_map c.aemeasurable F.continuous.aestronglyMeasurable,
    ←integral_sub (tame_int (pair_tame (weight_tame F) b)) (tame_int (pair_tame (weight_tame F) c))]
  refine (norm_integral_le_of_norm_le_const (C:=(L:ℝ)*(2*addedFraction n)) ?_).trans_eq (by simp)
  filter_upwards with z
  rw [←dist_eq_norm]
  exact (e.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (added_distance hb hn z) L.coe_nonneg)

theorem r102_marked_before_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {Λ : ProbabilityMeasure (PinPanel d)} (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k=>r102MarkedBarePanelLaw hg hb K (M k) d) atTop (𝓝 Λ)) :
    Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 Λ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at u ⊢
  intro f q e
  have j := u f q e
  obtain ⟨L,r⟩ := e
  let F : PinPanel d→ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have a : Tendsto (fun k=>(L:ℝ)*(2*addedFraction (M k))) atTop (𝓝 0) := by
    simpa using (((addedFraction_limit.comp t).const_mul (2:ℝ)).const_mul (L:ℝ))
  have b : Tendsto (fun k=>(∫ A,f A ∂(r102MarkedBeforePanelLaw hg hb K (M k) d).toMeasure) -
      ∫ A,f A ∂(r102MarkedBarePanelLaw hg hb K (M k) d).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ a
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with k h
    exact r102_marked_bare_lipschitz hg hb h K F r
  simpa only [sub_add_cancel,zero_add] using b.add j

/-- A single actual marked deleted subsequence in every arity, at the
same full marked retained weak limit. The starting finite marked law is
never replaced by an unmarked law. -/
theorem r102_marked_common_deleted_subsequence (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ→ℕ) (Λ : JointPanels), StrictMono φ ∧
      (∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M (φ k)) d) atTop (𝓝 (Λ d))) ∧
      Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M (φ k)))) atTop (𝓝 ρ) := by
  obtain ⟨φ,Λ,h,q⟩ := r102_marked_common_bare_subsequence hg hb K hρ
  exact ⟨φ,Λ,h,fun d=>r102_marked_before_limit hg hb K (hn.comp h.tendsto_atTop) (q d),
    hρ.comp h.tendsto_atTop⟩

end SK
end

/- SKR102MarkedDeletedArray.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

set_option maxHeartbeats 700000
variable {Γ β : ℝ} {d m : ℕ} {M : ℕ→ℕ} {Λ : JointPanels}

theorem r102_projective_pad_stabilizes (p : ∀ d m (r : Fin d↪Fin m),
      (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure) (r : Fin d ↪ ℕ) :
    ∀ᶠ k in atTop, (paddedJoint Λ k).map (panelRead r) = Λ d := by
  filter_upwards [eventually_gt_atTop (Finset.univ.sup r)] with k h
  have u (j : Fin d) : r j < k := lt_of_le_of_lt (Finset.le_sup (f:=r) (Finset.mem_univ j)) h
  let f : Fin d ↪ Fin k := ⟨fun j => ⟨r j,u j⟩,fun _ _ e => r.injective (congrArg Fin.val e)⟩
  have e : panelRead r ∘ padBlock (n:=k) = restrictPanel f := by
    funext B a
    simp [panelRead,padBlock,u,restrictPanel,f]
    rfl
  apply Subtype.ext
  change ((Λ k).toMeasure.map padBlock).map (panelRead r) = _
  rw [Measure.map_map (panel_continuous r).measurable (pad_continuous k).measurable,e]
  exact p _ _ f

theorem r102_projective_pad_coord_tight (p : ∀ d m (r : Fin d↪Fin m),
      (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure) (a : ℕ × ℕ) :
    IsTightMeasureSet (Set.range (fun n => (paddedJoint Λ n).toMeasure.map (fun x => x a))) := by
  let d := a.1+a.2+1
  let i : Fin d × Fin d := (⟨a.1,by unfold d;omega⟩,⟨a.2,by unfold d;omega⟩)
  let f := fun n => (paddedJoint Λ n).map (fun x => x a)
  have t : Tendsto f atTop (𝓝 ((Λ d).map (fun x => x i))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [r102_projective_pad_stabilizes p (initialPins d)] with n e
    rw [← e]
    apply Subtype.ext
    change ((paddedJoint Λ n).toMeasure.map (panelRead _)).map (fun B => B i) = _
    rw [Measure.map_map (measurable_pi_apply i) (panel_continuous _).measurable]
    rfl
  apply (isTightMeasureSet_of_isCompact_closure t.isCompact_insert_range.closure).subset
  rintro _ ⟨k,rfl⟩
  exact ⟨f k,Set.mem_insert_of_mem _ (Set.mem_range_self k),rfl⟩

theorem r102_projective_pad_compact (p : ∀ d m (r : Fin d↪Fin m),
      (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure) :
    IsCompact (closure (Set.range (paddedJoint Λ))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε h
  obtain ⟨u,v,w⟩ := ENNReal.exists_pos_sum_of_countable' h.ne' (ℕ × ℕ)
  choose K c b using fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (r102_projective_pad_coord_tight p i) (u i) (v i)
  refine ⟨Set.univ.pi K,isCompact_univ_pi c,?_⟩
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  have j : (Set.univ.pi K)ᶜ ⊆ ⋃ i, {x : FullBlocks | x i ∈ (K i)ᶜ} := by
    intro x g
    by_contra a
    exact g fun i _ => by_contra fun e => a (Set.mem_iUnion.mpr ⟨i,e⟩)
  refine (measure_mono j).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans w.le))
  intro i
  have z := b i _ (Set.mem_range_self k)
  rw [Measure.map_apply (measurable_pi_apply i) (c i).isClosed.measurableSet.compl] at z
  exact z

theorem r102_projective_deleted_array (p : ∀ d m (r : Fin d↪Fin m),
      (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure) :
    ∃ τ : ProbabilityMeasure FullBlocks, realizesPanels τ Λ := by
  obtain ⟨τ,_,ψ,t,v⟩ := (r102_projective_pad_compact p).tendsto_subseq (x:=paddedJoint Λ)
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨τ,fun {d} r => ?_⟩
  have q := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ v (panel_continuous r)
  have e := t.tendsto_atTop.eventually (r102_projective_pad_stabilizes p r)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique q (tendsto_const_nhds.congr' (e.mono fun _ b => b.symm)))

theorem r102_marked_deleted_array (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d))) :
    ∃ τ : ProbabilityMeasure FullBlocks, realizesPanels τ Λ :=
  r102_projective_deleted_array (fun _ _ r=>r102_marked_joint_project hg hb K p r)

end SK
end

/- SKR102MarkedSharedArray.lean -/
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ}

/-- One original fixed-mark, all-arity deleted subsequence, along the
same original retained limit, with the exchangeable array realizing
those literal deleted laws. No limit is substituted from K = 0. -/
theorem r102_marked_common_joint_array (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}
    (hM : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ→ℕ) (Λ : JointPanels) (τ : ProbabilityMeasure FullBlocks), StrictMono φ ∧
      (∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M (φ k)) d) atTop (𝓝 (Λ d))) ∧
      Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M (φ k)))) atTop (𝓝 ρ) ∧
      realizesPanels τ Λ := by
  obtain ⟨φ,Λ,hφ,hΛ,hret⟩ := r102_marked_common_deleted_subsequence hg hb K hM hρ
  obtain ⟨τ,hτ⟩ := r102_marked_deleted_array hg hb K hΛ
  exact ⟨φ,Λ,τ,hφ,hΛ,hret,hτ⟩

end SK

/- SKR102MarkedDeletedSupport.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d : ℕ} {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}
variable {Λ : JointPanels} {τ : ProbabilityMeasure FullBlocks}

theorem r102_marked_bare_same_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d))) :
    Tendsto (fun k=>r102MarkedBarePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at u ⊢
  intro f q e
  have j := u f q e
  obtain ⟨L,r⟩ := e
  let F : PinPanel d→ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have b : Tendsto (fun k=>(L:ℝ)*(2*addedFraction (M k))) atTop (𝓝 0) := by
    simpa using (((addedFraction_limit.comp t).const_mul (2:ℝ)).const_mul (L:ℝ))
  have z : Tendsto (fun k=>(∫ A,f A ∂(r102MarkedBeforePanelLaw hg hb K (M k) d).toMeasure) -
      ∫ A,f A ∂(r102MarkedBarePanelLaw hg hb K (M k) d).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ b
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with k h
    exact r102_marked_bare_lipschitz hg hb h K F r
  simpa only [sub_sub_cancel,sub_zero] using j.sub z

/-- The support inclusion needed to carry actual marked retained
properties to the true same-mark deleted geometry. Limits share the
same physical retained sequence. -/
theorem r102_marked_deleted_support (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hΛ : Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    {B : PinPanel d} (w : B∈(Λ d).toMeasure.support) :
    B∈(ρ.toMeasure.map (markedProjection d)).support := by
  rw [Measure.mem_support_iff_forall]
  intro U e
  obtain ⟨V,i,o,j⟩ := exists_mem_nhds_isClosed_subset e
  obtain ⟨W,k,g,l⟩ := mem_nhds_iff.mp i
  have q := (Measure.mem_support_iff_forall B).mp w W (g.mem_nhds l)
  have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (r102_marked_bare_same_limit hg hb K hn hΛ) g
  obtain ⟨c,c₀,c₁⟩ := exists_between q
  have c₂ : c ≠ ⊤ := (c₁.trans_le le_top).ne
  apply lt_of_lt_of_le _ (measure_mono j)
  rw [Measure.map_apply (marked_proj_cont d).measurable o.measurableSet]
  by_contra! y
  have z := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ (o.preimage (marked_proj_cont d))).trans y
  have v : (0:ℝ≥0∞)<ENNReal.ofReal (Real.exp (-rowBudget d β)*c.toReal) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (ENNReal.toReal_pos c₀.ne' c₂))
  obtain ⟨n,h,r,s⟩ := ((hn.eventually (eventually_gt_atTop 0)).and
    ((eventually_lt_of_lt_liminf (c₁.trans_le t)).and (eventually_lt_of_limsup_lt (z.trans_lt v)))).exists
  have b : c < (r102MarkedBarePanelLaw hg hb K (M n) d).toMeasure V :=
    r.trans_le (measure_mono k)
  exact (not_lt_of_ge (r102_marked_bare_event_lower hg hb h K o.measurableSet))
    ((ENNReal.toReal_lt_of_lt_ofReal s).trans (mul_lt_mul_of_pos_left
      ((ENNReal.toReal_lt_toReal c₂ (measure_ne_top _ _)).mpr b) (Real.exp_pos _)))

theorem r102_marked_array_panel_support (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (u : realizesPanels τ Λ) {A : FullBlocks} (z : A∈τ.toMeasure.support) (r : Fin d↪ℕ) :
    panelRead r A∈(ρ.toMeasure.map (markedProjection d)).support := by
  apply r102_marked_deleted_support hg hb K hn (hΛ d) hρ
  rw [←u r,Measure.mem_support_iff_forall]
  intro U h
  obtain ⟨V,i,o,j⟩ := mem_nhds_iff.mp h
  refine lt_of_lt_of_le ?_ (measure_mono i)
  rw [Measure.map_apply (panel_continuous _).measurable o.measurableSet]
  exact (Measure.mem_support_iff_forall A).mp z _ ((panel_continuous r).continuousAt (o.mem_nhds j))

/-- Isolate the actual off-diagonal part of marked clock stationarity
as a precise premise; it cannot be inferred from a plain finite batch
identity. Both retained and deleted laws stay on the same marked run. -/
theorem r102_marked_deleted_static (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j)))
    (u : realizesPanels τ Λ) {A : FullBlocks} (z : A∈τ.toMeasure.support) {i j : ℕ} (h : i≠j) :
    A (i,j)=cloneStaticProjection hb (A (i,j)) := by
  let r : Fin 2↪ℕ := ⟨![i,j],by
    intro b c
    fin_cases b <;> fin_cases c <;> simp [h,h.symm]⟩
  have o : IsClosed {B : PinPanel 2 | B (0,1)=cloneStaticProjection hb (B (0,1))} :=
    isClosed_eq (continuous_apply _) ((clone_static_projection_cont hb).comp (continuous_apply _))
  apply Measure.support_subset_of_isClosed o _ (r102_marked_array_panel_support hg hb K hn hΛ hρ u z r)
  apply (ae_map_iff (marked_proj_cont 2).measurable.aemeasurable o.measurableSet).mpr
  filter_upwards [hs] with x g
  exact g _ _ ((initialPins 2).injective.ne (by decide : (0:Fin 2)≠1))

end SK
end

/- SKR102DirectingClosedGeometry.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 600000
variable {β : ℝ} {hb : 0<β} {Λ : JointPanels}
variable {τ : ProbabilityMeasure FullBlocks}
theorem r102_geometry_error_sum (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (i N : ℕ) :
    ∑ n ∈ Finset.range N, (∫ A, jLoss hb i (2*n) n A ∂τ.toMeasure) ≤ 2 := by
  rw [← integral_finsetSum _ (fun n _ => tame_int (j_loss_tame hb i (2*n) n))]
  have H := integrable_finsetSum (μ:=τ.toMeasure) (Finset.range N)
    (fun n _ => tame_int (j_loss_tame hb i (2*n) n))
  refine (integral_mono_ae H (integrable_const (2:ℝ)) ?_).trans (by simp)
  filter_upwards [Measure.support_mem_ae] with A z
  obtain ⟨s,c⟩ := p z
  refine le_trans ?_ (show 2*(∑ n ∈ Finset.range N, jCoef (jCoord hb A) i n ^ 2) ≤ 2 by
    linarith [(j_energy s c i N).1])
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  refine (min_le_right _ _).trans ?_
  unfold jCoef
  have h := j_diag (j_rest s n) (2*n)
  have e := (j_energy s c (2*n) n).2
  rw [div_pow,Real.sq_sqrt (by linarith),← mul_div_assoc,le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+jRest (jCoord hb A) n (2*n) (2*n) ≤ 2)
    (sq_nonneg _)).trans_eq (mul_comm _ _)


theorem r102_geometry_vanish (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (u : realizesPanels τ Λ) (i j : ℕ) (h : i ≠ j) :
    ∀ᵐ A ∂τ.toMeasure, Tendsto (fun n => jRest (jCoord hb A) n (2*i+1) (2*j+1)) atTop (𝓝 0) := by
  have m (n : ℕ) (A : FullBlocks) : 0 ≤ jLoss hb (2*i+1) (2*j+1) n A :=
    le_min zero_le_one (sq_nonneg _)
  have w : Summable fun n => ∫ A, jLoss hb (2*i+1) (2*j+1) n A ∂τ.toMeasure := by
    apply summable_of_sum_range_le (fun n => integral_nonneg (m n)) (c:=2)
    intro N
    simp_rw [j_exchange hb u i j _ h]
    exact r102_geometry_error_sum p _ N
  filter_upwards [summable_hits (fun n => j_loss_tame hb (2*i+1) (2*j+1) n) m w] with A z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have l := z.sqrt
  rw [Real.sqrt_zero] at l
  refine l.congr' ?_
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with n e
  unfold jLoss at e ⊢
  rw [min_eq_right (by exact ((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le),Real.sqrt_sq_eq_abs]
theorem r102_geometry_blocks (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (s : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,i≠j→
      A (i,j)=cloneStaticProjection hb (A (i,j)))
    (u : realizesPanels τ Λ) :
    ∀ᵐ A ∂τ.toMeasure, ∀ i j, gramBlocks hb (jZ hb A) (i,j) = A (2*i+1,2*j+1) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · subst j
    exact Eventually.of_forall fun A => by simp [gramBlocks,jZ]
  filter_upwards [Measure.support_mem_ae,r102_geometry_vanish p u i j h] with A z l
  simp only [gramBlocks,jZ,if_neg h,j_vec_inner (p z) i j l]
  exact (s z _ _ (show 2*i+1 ≠ 2*j+1 by omega)).symm

theorem r102_geometry_panels (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (s : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,i≠j→
      A (i,j)=cloneStaticProjection hb (A (i,j)))
    (u : realizesPanels τ Λ) (d : ℕ) :
    ((jLaw hb τ).toMeasure.map (jHead d)).map (gramPanel hb) = (Λ d).toMeasure := by
  let r : Fin d ↪ ℕ := ⟨fun i => 2*i.val+1,fun i j h => Fin.ext (by dsimp at h; omega)⟩
  change ((τ.toMeasure.map (jZ hb)).map _).map _ = _
  rw [Measure.map_map (j_head_meas _) (j_z_meas hb),
    Measure.map_map (j_gram_cont hb).measurable ((j_head_meas _).comp (j_z_meas hb)),← u r]
  apply Measure.map_congr
  filter_upwards [r102_geometry_blocks p s u] with A w
  funext t
  have v := w t.1.val t.2.val
  simp only [gramBlocks,Fin.val_inj] at v
  exact v
theorem r102_geometry_admissible_in {τ : ProbabilityMeasure FullBlocks}
    (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (s : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,i≠j→
      A (i,j)=cloneStaticProjection hb (A (i,j)))
    (pair : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,
      jPair (A (i,i)) (A (j,j)) (A (i,j)))
    (u : realizesPanels τ Λ) :
    ∀ᵐ A ∂τ.toMeasure, admissiblePoint hb (jZ hb A 0) := by
  filter_upwards [j_recurrent hb u,Measure.support_mem_ae,r102_geometry_blocks p s u] with A w g l
  exact j_adm_limit hb (jZ hb A) (j_vec_bound (p g) 0) (fun i=>by rw [l 0 i]; exact pair g (2*0+1) (2*i+1)) w

theorem r102_geometry_admissible {τ : ProbabilityMeasure FullBlocks}
    (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (s : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,i≠j→
      A (i,j)=cloneStaticProjection hb (A (i,j)))
    (pair : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,
      jPair (A (i,i)) (A (j,j)) (A (i,j)))
    (u : realizesPanels τ Λ) :
    ∀ᵐ z ∂(jLaw hb τ).toMeasure, admissiblePoint hb (z 0) := by
  have k : MeasurableSet {z : GramSample | admissiblePoint hb (z 0)} :=
    (j_adm_closed hb).measurableSet.preimage (measurable_pi_apply 0)
  have w := (ae_map_iff (μ:=τ.toMeasure) (p:=fun z => admissiblePoint hb (z 0))
    (j_z_meas hb).aemeasurable k).mpr (r102_geometry_admissible_in p s pair u)
  exact w
/-- Representation step of Pass 15 factored at its closed path geometry and
off-diagonal static support, rather than specialized to K=0. -/
theorem r102_directing_from_closed_geometry
    (p : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→JPos (jCoord hb A) ∧ ∀ i,jCoord hb A i i≤1)
    (s : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,i≠j→
      A (i,j)=cloneStaticProjection hb (A (i,j)))
    (pair : ∀ ⦃A : FullBlocks⦄, A∈τ.toMeasure.support→∀ i j,
      jPair (A (i,i)) (A (j,j)) (A (i,j)))
    (u : realizesPanels τ Λ) :
    ∃ ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint),
      (∀ d (F : PinPanel d→ᵇ ℝ),
        (∫ A,F A ∂(Λ d).toMeasure)=
          ∫ ω,∫ x,F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) ∧
      ∀ᵐ ω ∂ξ.toMeasure,∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b := by
  have e := j_invariant hb u
  refine ⟨jXi (jLaw hb τ),fun d F=>?_,j_adm_mix e (r102_geometry_admissible p s pair u)⟩
  rw [←r102_geometry_panels p s u d,integral_map (j_gram_cont hb).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  exact j_mixture e (f:=fun x=>F (gramPanel hb x))
    ⟨(F.continuous.comp (j_gram_cont hb)).measurable,‖F‖,fun x=>by
      simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (gramPanel hb x)⟩

end SK
end

/- SKR102MarkedGramDirecting.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 600000
variable {Γ β : ℝ} {d n : ℕ} {A : FullBlocks} {M : ℕ→ℕ}
variable {Λ : JointPanels} {τ : ProbabilityMeasure FullBlocks} {ρ : ProbabilityMeasure CloneRetained}

theorem r102_marked_deleted_closed (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (u : realizesPanels τ Λ) (z : A∈τ.toMeasure.support) (r : Fin d↪ℕ)
    {C : Set (PinPanel d)} (o : IsClosed C)
    (f : ∀ k (y : Fin d→History (M k)),clone_original_full_overlap_panel β y∈C) :
    panelRead r A∈C := by
  have hμ (k) : (r102MarkedBeforePanelLaw hg hb K (M k) d).toMeasure C=1 := by
    unfold r102MarkedBeforePanelLaw measuredPush
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply
      (show Measurable (fun z : Sample (M k)×(Fin d→History (M k))=>
        clone_original_full_overlap_panel β z.2) from
        (Measurable.of_eval fun _=>clone_panel_full_meas ..).comp measurable_snd) o.measurableSet]
    have E : (fun z : Sample (M k)×(Fin d→History (M k))=>
        clone_original_full_overlap_panel β z.2) ⁻¹' C = Set.univ :=
      Set.eq_univ_of_forall (fun z=>f k z.2)
    rw [E,measure_univ]
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (p d) o
  simp_rw [hμ] at he
  rw [limsup_const] at he
  have h : ∀ᵐ B ∂(Λ d).toMeasure,B∈C :=
    (mem_ae_iff_prob_eq_one o.measurableSet).mpr (le_antisymm prob_le_one he)
  apply Measure.support_subset_of_isClosed o h
  rw [←u r,Measure.mem_support_iff_forall]
  intro U uU
  obtain ⟨V,i,oV,j⟩ := mem_nhds_iff.mp uU
  refine lt_of_lt_of_le ?_ (measure_mono i)
  rw [Measure.map_apply (panel_continuous _).measurable oV.measurableSet]
  exact (Measure.mem_support_iff_forall A).mp z _ ((panel_continuous r).continuousAt (oV.mem_nhds j))

theorem r102_marked_deleted_history (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (r : Fin d → ℕ)
    {C : Set (PinPanel d)} (o : IsClosed C)
    (f : ∀ k (y : Fin d → History (M k)), clone_original_full_overlap_panel β y ∈ C) :
    (fun t : Fin d × Fin d => A (r t.1,r t.2)) ∈ C := by
  let N := Finset.univ.sup r + 1
  let v : Fin d → Fin N := fun j => ⟨r j, Nat.lt_succ_of_le (Finset.le_sup (f:=r) (mem_univ j))⟩
  let U : PinPanel N → PinPanel d := fun B t => B (v t.1,v t.2)
  have c : Continuous U := continuous_pi fun _ => continuous_apply _
  exact r102_marked_deleted_closed hg hb K p u z (initialPins N) (o.preimage c) (fun k y => f k (y ∘ v))

theorem r102_marked_deleted_positive (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) :
    JPos (jCoord hb A) ∧ ∀ i, jCoord hb A i i ≤ 1 := by
  refine ⟨⟨fun i j => ?_,fun n r b => ?_⟩,fun i => ?_⟩
  · have o : IsClosed {B : PinPanel 2 | inner ℝ (probeMark hb 0) (B (0,1)) =
        inner ℝ (probeMark hb 0) (B (1,0))} := isClosed_eq (by fun_prop) (by fun_prop)
    apply r102_marked_deleted_history hg hb K p u z ![i,j] o
    intro k y
    change inner ℝ _ (Rblock β (y 0) (y 1)) = inner ℝ _ (Rblock β (y 1) (y 0))
    simp only [static_project hb,static_formula]
    simp [mul_comm]
  · have o : IsClosed {B : PinPanel n | 0 ≤ ∑ i, ∑ j, b i*b j*inner ℝ (probeMark hb 0) (B (i,j))} :=
      isClosed_le continuous_const (by fun_prop)
    exact r102_marked_deleted_history hg hb K p u z r o (fun _ y => j_square hb y b)
  · have o : IsClosed {B : PinPanel 1 | ‖B (0,0)‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have h : ‖A (i,i)‖ ≤ 1 := r102_marked_deleted_history hg hb K p u z (fun _ => i) o (fun _ y => cross_unit β (y 0) (y 0))
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_one₀ (probe_cap hb 0) (norm_nonneg _) h)

theorem r102_marked_deleted_pair (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (p : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (i j : ℕ) :
    jPair (A (i,i)) (A (j,j)) (A (i,j)) := by
  let v : PinPanel 2 → Kern × Kern × Kern := fun B => (B (0,0),B (1,1),B (0,1))
  have h : Continuous v := by unfold v; fun_prop
  exact r102_marked_deleted_history hg hb K p u z ![i,j] (j_pair_closed.preimage h) fun _ y =>
    ⟨cross_unit β (y 0) (y 0),(positive_diagonal β (y 0)).1,rank_gram β (y 0) (y 1)⟩

/-- Use the one genuine marked array already obtained on the shared
deleted/retained subsequence to construct its Gram directing law. -/
theorem r102_marked_gram_directing_of_array (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j)))
    (u : realizesPanels τ Λ) :
    ∃ ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint),
      (∀ d (F : PinPanel d→ᵇ ℝ),
        (∫ A,F A ∂(Λ d).toMeasure)=
          ∫ ω,∫ x,F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) ∧
      ∀ᵐ ω ∂ξ.toMeasure,∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b := by
  exact r102_directing_from_closed_geometry
    (fun ⦃_⦄ z=>r102_marked_deleted_positive hg hb K hΛ u z)
    (fun ⦃_⦄ z i j h=>r102_marked_deleted_static hg hb K hn hΛ hρ hs u z h)
    (fun ⦃_⦄ z i j=>r102_marked_deleted_pair hg hb K hΛ u z i j) u

/-- Construct the actual same-mark Gram directing law on the shared
weakly convergent deleted+retained sequence. Literal marked retained
off-diagonal stationarity is the one model-side premise here, not a
property inferred from averaging over Gaussian rows. -/
theorem r102_marked_gram_directing (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j))) :
    ∃ ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint),
      (∀ d (F : PinPanel d→ᵇ ℝ),
        (∫ A,F A ∂(Λ d).toMeasure)=
          ∫ ω,∫ x,F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) ∧
      ∀ᵐ ω ∂ξ.toMeasure,∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b := by
  obtain ⟨τ,u⟩ := r102_marked_deleted_array hg hb K hΛ
  exact r102_marked_gram_directing_of_array hg hb K hn hΛ hρ hs u

end SK
end

/- SKR102MarkedOriginalFieldPhysical.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ}

/-- Actual fixed positive-mark scalar field matching before final
conditional-table transport. The common deleted subsequence, directing
law and Gaussian field are constructed from the true retained weak
limit, with no assumed field-law matching. The marked off-diagonal
stationarity input is kept exactly where source Gram geometry uses it. -/
theorem r102_marked_original_field_from_retained (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j))) :
    ∃ (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint))
      (μ : ProbabilityMeasure (ℕ→ℝ)) (Y : (ℕ→ℝ)→GramPoint→ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ.toMeasure Y) ∧
      ∀ d m (r : Fin d↪ℕ) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ), (∀ B,|F B|≤1) →
        (∫ x,finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure) =
          ∫ ω,∫ g,r102MarkedRandomConditionalGain Γ hb K ω (Y g) l F
            ∂μ.toMeasure ∂ξ.toMeasure := by
  obtain ⟨φ,Λ,τ,hφ,hΛ,qρ,hτ⟩ := r102_marked_common_joint_array hg hb K hn hρ
  have h' : Tendsto (fun k=>M (φ k)) atTop atTop := hn.comp hφ.tendsto_atTop
  obtain ⟨ξ,w,a⟩ := r102_marked_gram_directing_of_array hg hb K h' hΛ qρ hs hτ
  obtain ⟨μ,Y,m,f,r⟩ := r102_marked_original_common_field hg hb K h' hΛ qρ ξ w a
  exact ⟨ξ,μ,Y,m,f,r⟩

end SK
end

/- SKR102MarkedNormalizedSuccessorPanel.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d m : ℕ} {P : Type} [MeasurableSpace P]
variable {ω : ProbabilityMeasure GramPoint} {μ : Measure P} [IsProbabilityMeasure μ]
variable {Y : P→GramPoint→ℝ}

theorem r102_marked_cavity_weight_minorize (hg : 0≤Γ) (hb : 0<β) (K D : Kern)
    (s y B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    Real.exp (-2*B)*cavityW Γ hb D s y ≤ r102MarkedCavityWeight Γ hb K D s y := by
  have := free_prob hg hb 1
  have k := local_tilt_tame β K 1
  have r : Tame (siteExponent hb D s y) := spin_bounded β ((β^2/2)•D) s y
  unfold r102MarkedCavityWeight ringLaw
  rw [r102_ring_expoz_additive k]
  apply (le_div_iff₀ (expo_pos k)).mpr
  have hZ : expoZ (freeLoops 1 Γ β) (localMark β K)≤Real.exp B := by
    unfold expoZ
    exact (integral_mono (tame_int (tame_exp k)) (integrable_const (Real.exp B))
      (fun t=>Real.exp_le_exp.mpr ((le_abs_self _).trans (hB t)))).trans_eq (by simp)
  have hN : Real.exp (-B)*cavityW Γ hb D s y ≤
      expoZ (freeLoops 1 Γ β) (fun p=>localMark β K p+siteExponent hb D s y p) := by
    unfold cavityW
    simp only [expoZ]
    rw [←integral_const_mul]
    apply integral_mono ((tame_int (tame_exp r)).const_mul _) (tame_int (tame_exp (tame_add k r)))
    intro p
    change Real.exp (-B)*Real.exp (siteExponent hb D s y p)≤Real.exp (localMark β K p+siteExponent hb D s y p)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have a := (neg_le_abs (localMark β K p)).trans (hB p)
    linarith
  refine (mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le (expo_pos r).le)).trans ?_
  rw [mul_right_comm,←Real.exp_add,show -2*B+B = -B by ring]
  exact hN

def r102MarkedScaledWeight (Γ : ℝ) (hb : 0<β) (K : Kern) (B : ℝ)
    (Y : GramPoint→ℝ) (p : GramPoint) :=
  Real.exp (2*B)*r102MarkedOneW Γ hb K Y p


theorem r102_marked_usable_signed_weight (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (h : fieldMarginals hb ω.toMeasure μ Y) :
    ∀ᵐ g ∂μ, usableWeight ω.toMeasure (r102MarkedScaledWeight Γ hb K B (Y g)) := by
  have hm := r102_marked_weight_joint_meas hg hb K h.1
  filter_upwards [r102_marked_field_mass_control hg hb K h,(field_mass_control hg h).2] with g m f
  have a := hm.comp (measurable_const.prodMk measurable_id : Measurable (fun b : GramPoint=>(g,b)))
  refine ⟨a.const_mul _,m.const_mul _,?_⟩
  filter_upwards [f.2.2] with p w
  have b := mul_le_mul_of_nonneg_left
    (r102_marked_cavity_weight_minorize hg hb K p.2 (gramRadius p) (Y g p) B hB) (Real.exp_pos (2*B)).le
  have e : Real.exp (2*B)*Real.exp (-2*B)=1 := by rw [←Real.exp_add,show 2*B+-2*B=0 by ring,Real.exp_zero]
  rw [←mul_assoc,e,one_mul] at b
  exact w.trans b

def r102MarkedSuccessorDraw (Γ : ℝ) (hb : 0<β) (K : Kern) (B : ℝ)
    (ω : ProbabilityMeasure GramPoint) (Y : GramPoint→ℝ) :=
  weightedDraw ω.toMeasure (r102MarkedScaledWeight Γ hb K B Y)

/-- Same actual marked Gaussian gain is a tensor draw from its own
normalized marked successor, with exactly the shifted one-site
thermal moments. The harmless constant chosen for the usableWeight
contract cancels algebraically. -/
theorem r102_marked_successor_panel_normalization (hb : 0<β) (K : Kern) (B : ℝ)
    {Y : GramPoint→ℝ}
    (hW : usableWeight ω.toMeasure (r102MarkedScaledWeight Γ hb K B Y))
    (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    (∫ x,r102MarkedGaussianThermalGain Γ hb K Y x l F
      ∂Measure.pi (fun _ : Fin d=>r102MarkedSuccessorDraw Γ hb K B ω Y)) =
      r102MarkedRandomConditionalGain Γ hb K ω Y l F := by
  rw [r102MarkedSuccessorDraw,panel_normalization hW]
  let c := Real.exp (2*B)
  have hc : c^d≠0 := pow_ne_zero _ (Real.exp_pos _).ne'
  let W := r102MarkedOneW Γ hb K Y
  have e (x : Fin d→GramPoint) :
      jointWeight d (r102MarkedScaledWeight Γ hb K B Y) x = c^d*(∏ i,W (x i)) := by
    unfold jointWeight r102MarkedScaledWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
  simp_rw [e,mul_assoc,integral_const_mul]
  change (c^d*(∫ x,(∏ i,W (x i))*r102MarkedGaussianThermalGain Γ hb K Y x l F
      ∂Measure.pi (fun _ : Fin d=>ω.toMeasure))) /
      (∫ b,c*W b ∂ω.toMeasure)^d = _
  rw [integral_const_mul,mul_pow,mul_div_mul_left _ _ hc]
  rfl

end SK
end

/- SKR102MarkedPosteriorCommonBias.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 600000

variable {Γ β : ℝ} {hb : 0<β} {d m : ℕ}
variable {ρ : ProbabilityMeasure CloneRetained} {π : ProbabilityMeasure BiasTape}

def r102MarkedBiasShift (β : ℝ) (K : Kern) (b : PointBias) : PointBias :=
  (clonePrimalMarkedLikelihoodCenter β K b.1,b.2.1,b.2.2)

theorem r102_marked_bias_shift_cont (β : ℝ) (K : Kern) :
    Continuous (r102MarkedBiasShift β K) := by
  unfold r102MarkedBiasShift clonePrimalMarkedLikelihoodCenter
  fun_prop

def r102MarkedBiasWord (Γ : ℝ) (hb : 0<β) (K : Kern) (r : Fin d↪ℕ) (l : Fin m→Fin d) (u : BiasTape) :=
  ∏ i,fieldPower Γ hb (Finset.univ.filter (fun a : Fin m=>l a=i)).card
    (r102MarkedBiasShift β K (pinnedBias hb (r i) u))

theorem r102_marked_bias_cap (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (r : Fin d↪ℕ) (l : Fin m→Fin d) (u : BiasTape) :
    |r102MarkedBiasWord Γ hb K r l u|≤1 := by
  rw [r102MarkedBiasWord,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun _ _=>local_power_cap hg hb ..)

theorem r102_marked_bias_tame (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (r : Fin d↪ℕ) (l : Fin m→Fin d) : Tame (r102MarkedBiasWord Γ hb K r l) := by
  refine ⟨?_,1,r102_marked_bias_cap hg hb K r l⟩
  unfold r102MarkedBiasWord
  exact Finset.measurable_prod _ fun i _=>
    ((power_cont hg hb _).comp (r102_marked_bias_shift_cont β K)).measurable.comp
      (pinned_bias_meas hb (r i))

def r102MarkedCylinderBias (Γ : ℝ) (hb : 0 < β) (K : Kern) (ρ : ProbabilityMeasure CloneRetained)
    (π : ProbabilityMeasure BiasTape) :=
  π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst ∧
  ∀ (d m n : ℕ) (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel n →ᵇ ℝ),
    (∫ x, F (panelRead (initialPins n) x.1) * labelMoment true (cloneGlobalMomentKey r l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins n) u.1) * r102MarkedBiasWord Γ hb K r l u ∂π.toMeasure

theorem r102_marked_full_bias_test (hg : 0 ≤ Γ) (K : Kern) (a : r102MarkedCylinderBias Γ hb K ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : FullBlocks →ᵇ ℝ) :
    (∫ x, F x.1 * labelMoment true (cloneGlobalMomentKey r l) x ∂ρ.toMeasure) =
    ∫ x, F x.1 * posteriorValue π (r102MarkedBiasWord Γ hb K r l) x.1 ∂ρ.toMeasure := by
  have v := r102_marked_bias_tame hg hb K r l
  have t := posterior_tame π v.1 (r102_marked_bias_cap hg hb K r l)
  rw [← integral_map (f:=fun A => F A * posteriorValue π (r102MarkedBiasWord Γ hb K r l) A) (μ:=ρ.toMeasure) measurable_fst.aemeasurable
    (F.continuous.measurable.mul t.1).aestronglyMeasurable,← a.1,← posterior_integral π v]
  apply tendsto_nhds_unique (panel_weight_limit ρ F true (cloneGlobalMomentKey r l))
  simp_rw [a.2]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · exact .of_forall fun n => ((((panelWeight F n).continuous.comp
      ((panel_continuous _).comp continuous_fst)).measurable).mul v.1).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun u => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact r102_marked_bias_cap hg hb K r l u)).trans
      (F.norm_coe_le_norm (padBlock (panelRead (initialPins n) u.1)))
  · exact integrable_const _
  · exact .of_forall fun u => (F.continuous.continuousAt.tendsto.comp (pad_tendsto u.1)).mul
      tendsto_const_nhds

theorem r102_marked_fixed_bias_conditional (hg : 0 ≤ Γ) (K : Kern) (a : r102MarkedCylinderBias Γ hb K ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    ∀ᵐ x ∂ρ.toMeasure, restoredMean ρ x (cloneGlobalMomentKey r l) =
      posteriorValue π (r102MarkedBiasWord Γ hb K r l) x.1 := by
  let C := posteriorValue π (r102MarkedBiasWord Γ hb K r l)
  obtain ⟨v,t⟩ := posterior_tame π (r102_marked_bias_tame hg hb K r l).1 (r102_marked_bias_cap hg hb K r l)
  let B := fun x : CloneRetained => C x.1
  have m : Measurable B := v.comp measurable_fst
  have b : ∀ x, |B x| ≤ 1 := fun x => t x.1
  have c : Measurable[blockField] B := v.comp (measurable_iff_comap_le.mpr le_rfl)
  have e := clone_conditional_mean_from_continuous_test ρ.toMeasure measurable_fst
    (label_cont true (cloneGlobalMomentKey r l)).measurable m (label_cap _ _) b
    (r102_marked_full_bias_test hg K a r l)
  rw [condExp_of_stronglyMeasurable (measurable_iff_comap_le.mp measurable_fst)
    c.stronglyMeasurable (tame_int (show Tame B from ⟨m,1,b⟩))] at e
  exact e

theorem r102_marked_all_bias_conditional (hg : 0 ≤ Γ) (K : Kern) (a : r102MarkedCylinderBias Γ hb K ρ π) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ d m (r : Fin d ↪ ℕ) (l : Fin m → Fin d),
      restoredMean ρ x (cloneGlobalMomentKey r l) = posteriorValue π (r102MarkedBiasWord Γ hb K r l) x.1 := by
  apply ae_all_iff.mpr
  intro d
  have : Countable (Fin d ↪ ℕ) := Function.Injective.countable
    (f:=fun r : Fin d ↪ ℕ => (r : Fin d → ℕ)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun l => r102_marked_fixed_bias_conditional hg K a r l
def r102MarkedSameBiasPower (Γ : ℝ) (hb : 0 < β) (K : Kern) (A : FullBlocks) (j : ℕ)
    (l : Fin m → Fin d) (y : ℝ) :=
  ∏ i, fieldPower Γ hb (Finset.univ.filter (fun a : Fin m => l a = i)).card
    (clonePrimalMarkedLikelihoodCenter β K (A (j,j)),cloneActualDualRadius hb (blockCompletion A) j,y)

theorem r102_marked_posterior_power_limit (hg : 0 ≤ Γ) (K : Kern) {A : FullBlocks} {R : BlockScan}
    (p : ∀ᵐ y ∂biasPosterior π A, scanGood hb R (A,y)) (j : ℕ) (l : Fin m → Fin d) :
    Tendsto (fun n => posteriorValue π (r102MarkedBiasWord Γ hb K (R j d n A) l) A) atTop
      (𝓝 (∫ y, r102MarkedSameBiasPower Γ hb K A j l y ∂(commonBias π A j).toMeasure)) := by
  have c : Continuous (r102MarkedSameBiasPower Γ hb K A j l) := by
    unfold r102MarkedSameBiasPower
    apply continuous_finsetProd
    intro i _
    exact (power_cont hg hb (Finset.univ.filter (fun a : Fin m => l a = i)).card).comp (f:=fun y : ℝ => (clonePrimalMarkedLikelihoodCenter β K (A (j,j)),cloneActualDualRadius hb (blockCompletion A) j,y)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [commonBias,ProbabilityMeasure.coe_mk,integral_map (measurable_pi_apply _).aemeasurable
    c.aestronglyMeasurable]
  unfold posteriorValue
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun n => ((r102_marked_bias_tame hg hb K (R j d n A) l).1.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (r102_marked_bias_cap hg hb K (R j d n A) l (A,y))) (integrable_const _) ?_
  filter_upwards [p] with y b
  unfold r102MarkedBiasWord r102MarkedSameBiasPower
  apply tendsto_finsetProd
  intro i _
  exact ((power_cont hg hb (Finset.univ.filter (fun a : Fin m => l a = i)).card).tendsto (r102MarkedBiasShift β K (pinnedBias hb j (A,y)))).comp (((r102_marked_bias_shift_cont β K).tendsto (pinnedBias hb j (A,y))).comp ((b j d).2 i))

theorem r102_marked_posterior_identification (hg : 0 ≤ Γ) (K : Kern) (a : r102MarkedCylinderBias Γ hb K ρ π) {R : BlockScan}
    (p : ∀ᵐ u ∂π.toMeasure, scanGood hb R u) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j d,
      Tendsto (fun n => panelRead (R j d n x.1) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
      ∀ m (l : Fin m → Fin d),
        Tendsto (fun n => restoredMean ρ x (cloneGlobalMomentKey (R j d n x.1) l)) atTop
          (𝓝 (∫ y, r102MarkedSameBiasPower Γ hb K x.1 j l y ∂(commonBias π x.1 j).toMeasure)) := by
  rw [← bias_comp π,a.1] at p
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (Measure.ae_ae_of_ae_compProd p),
    r102_marked_all_bias_conditional hg K a] with x h v
  intro j d
  obtain ⟨y,hy⟩ := h.exists
  refine ⟨(hy j d).1,fun _ l => ?_⟩
  exact (r102_marked_posterior_power_limit hg K h j l).congr (fun n => (v _ _ _ l).symm)

end SK
end

/- SKR102MarkedSuccessorKernel.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 600000

variable {Γ β : ℝ} {hb : 0<β}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {Y : P→GramPoint→ℝ}

def r102MarkedDrawnKernel (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) :
    Kernel (ProbabilityMeasure GramPoint×P) GramPoint :=
  tiltedKernel (unshifted directingKernel P) (fun z=>r102MarkedScaledWeight Γ hb K B (Y z.2)) (by
    unfold r102MarkedScaledWeight
    exact ((r102_marked_weight_joint_meas hg hb K h).comp
      (show Measurable (fun z : (ProbabilityMeasure GramPoint×P)×GramPoint=>(z.1.2,z.2))
        by fun_prop)).const_mul _)

instance r102_marked_drawn_markov (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) : IsMarkovKernel (r102MarkedDrawnKernel hg hb K B h) :=
  tilted_is_markov _ _ _

def r102MarkedSuccessorMeasure (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)) (μ : Measure P)
    (h : Measurable (Function.uncurry Y)) :=
  ξ.toMeasure.prod μ ⊗ₘ streamKernel (r102MarkedDrawnKernel hg hb K B h)

instance r102_marked_successor_prob (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) :
    IsProbabilityMeasure (r102MarkedSuccessorMeasure hg hb K B ξ μ h) := by
  unfold r102MarkedSuccessorMeasure
  infer_instance

def r102MarkedSuccessorLaw (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : Measurable (Function.uncurry Y)) : ProbabilityMeasure BiasTape :=
  ⟨(r102MarkedSuccessorMeasure hg hb K B ξ μ h).map (reachedTape (ProbabilityMeasure GramPoint) hb Y),
   ((Measure.isProbabilityMeasure_map_iff (reached_meas (ProbabilityMeasure GramPoint) hb h).aemeasurable).2 inferInstance)⟩

theorem r102_marked_successor_on_valid (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) (ω : ProbabilityMeasure GramPoint) (g : P)
    (u : usableWeight ω.toMeasure (r102MarkedScaledWeight Γ hb K B (Y g))) :
    r102MarkedDrawnKernel hg hb K B h (ω,g) =
      r102MarkedSuccessorDraw Γ hb K B ω (Y g) :=
  tilted_on_valid (κ:=unshifted directingKernel P)
    (W:=fun z=>r102MarkedScaledWeight Γ hb K B (Y z.2)) _ _ u

/-- At almost every exact common original field and directing point,
the new successor uses its own normalized marked bias projection.
No K=0 successor is substituted. -/
theorem r102_marked_successor_normalized (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (v : ∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ Y) :
    ∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ g ∂μ,
      let W := r102MarkedScaledWeight Γ hb K B (Y g)
      let ν := r102MarkedDrawnKernel hg hb K B h (ω,g)
      Integrable W ω.toMeasure ∧ 1≤(∫ z,W z ∂ω.toMeasure) ∧
      ν≪ω.toMeasure ∧ ω.toMeasure≪ν ∧
      ∀ F : GramPoint→ℝ,(∫ z,F z ∂ν)=(∫ z,W z*F z ∂ω.toMeasure)/(∫ z,W z ∂ω.toMeasure) := by
  filter_upwards [v] with ω w
  filter_upwards [r102_marked_usable_signed_weight hg hb K B hB w] with g u
  dsimp only
  rw [r102_marked_successor_on_valid hg hb K B h ω g u]
  exact ⟨u.2.1,weight_mass u,(weighted_equiv u).1,(weighted_equiv u).2,weight_integral u⟩

omit [IsProbabilityMeasure μ] in
theorem r102_marked_successor_return (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) :
    ∀ᵐ z ∂r102MarkedSuccessorMeasure hg hb K B ξ μ h,
      nearMarked z.2 ∧ (frameRegular hb (gramBlocks hb z.2)→decodedGram hb z.2) := by
  apply Measure.ae_compProd_of_ae_ae
  · exact (measurable_snd returns_meas).inter
      (((measurable_snd ((gram_continuous_blocks hb).measurable
        (frame_meas hb))).compl).union (measurable_snd (decoded_meas hb)) |>.congr
          (by ext;simp [imp_iff_not_or];rfl))
  filter_upwards with t
  exact (stream_returns (r102MarkedDrawnKernel hg hb K B h t)).and
    (stream_radius (r102MarkedDrawnKernel hg hb K B h t) hb)

end SK
end

/- SKR102MarkedNormalizedJointRead.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 800000

variable {Γ β : ℝ} {hb : 0<β} {d m : ℕ}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {Y : P→GramPoint→ℝ}

theorem r102_marked_gaussian_gain_cap (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (Y₀ : GramPoint→ℝ) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) (x : Fin d→GramPoint) :
    |r102MarkedGaussianThermalGain Γ hb K Y₀ x l F|≤‖F‖ := by
  unfold r102MarkedGaussianThermalGain
  rw [abs_mul,Finset.abs_prod]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _=>abs_nonneg _)
    (fun _ _=>local_power_cap hg hb ..))).trans ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _))

private theorem r102_gain_fields (Γ : ℝ) (hb : 0<β) (K : Kern)
    (Y₀ : GramPoint → ℝ) (x : Fin d→GramPoint) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    r102MarkedGaussianThermalGain Γ hb K Y₀ x l F =
      F (gramPanel hb x) * ∏ i : Fin d, fieldPower Γ hb
        (Finset.univ.filter (fun a : Fin m=>l a=i)).card
        (r102MarkedBiasShift β K ((x i).2,gramRadius (x i),Y₀ (x i))) := rfl

private theorem r102_moving_gain_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {Q : Type} [MeasurableSpace Q] (Y₀ : Q → GramPoint → ℝ) (X : Q → Fin d → GramPoint)
    (hX : Measurable X) (hY : ∀ i, Measurable (fun z => Y₀ z (X z i)))
    (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    Measurable (fun z=>r102MarkedGaussianThermalGain Γ hb K (Y₀ z) (X z) l F) := by
  simp_rw [r102_gain_fields]
  refine Measurable.mul (F.continuous.measurable.comp ((j_gram_cont hb).measurable.comp hX))
    (Finset.measurable_prod _ fun i _=>?_ )
  have hi : Measurable (fun z => X z i) := (measurable_pi_apply i).comp hX
  have p : Measurable (fun z => ((X z i).2,gramRadius (X z i),Y₀ z (X z i))) :=
    hi.snd.prodMk ((hi.fst.norm.pow_const 2).prodMk (hY i))
  exact (power_cont hg hb (Finset.univ.filter (fun a : Fin m=>l a=i)).card).measurable.comp
    ((r102_marked_bias_shift_cont β K).measurable.comp p)

theorem r102_marked_gaussian_gain_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {Y₀ : GramPoint→ℝ} (hY : Measurable Y₀) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    Measurable (fun x=>r102MarkedGaussianThermalGain Γ hb K Y₀ x l F) :=
  r102_moving_gain_meas hg hb K (fun _ => Y₀) id measurable_id
    (fun i=>hY.comp (measurable_pi_apply i)) l F

theorem r102_marked_joint_read (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (v : ∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ Y)
    (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ)
    (e : ∀ᵐ z ∂r102MarkedSuccessorMeasure hg hb K B ξ μ h,m=0∨decodedGram hb z.2) :
    (∫ u,F (panelRead (initialPins d) u.1)*r102MarkedBiasWord Γ hb K (initialPins d) l u
      ∂(r102MarkedSuccessorLaw hg hb K B ξ μ h).toMeasure) =
      ∫ ω,∫ g,r102MarkedRandomConditionalGain Γ hb K ω (Y g) l F ∂μ ∂ξ.toMeasure := by
  let T := ProbabilityMeasure GramPoint
  let κ := streamKernel (r102MarkedDrawnKernel hg hb K B h)
  let A (u : BiasTape) := F (panelRead (initialPins d) u.1) * r102MarkedBiasWord Γ hb K (initialPins d) l u
  let f := A ∘ reachedTape T hb Y
  let C (r : Reach T P) := r102MarkedGaussianThermalGain Γ hb K (Y r.1.2) (fun i=>r.2 i.val) l F
  have tA : Tame A := tame_mul
    (pair_tame (weight_tame F) ((panel_continuous (initialPins d)).measurable.comp measurable_fst))
    (r102_marked_bias_tame hg hb K (initialPins d) l)
  have fC : f=ᵐ[r102MarkedSuccessorMeasure hg hb K B ξ μ h] C := by
    filter_upwards [e] with z a
    rcases a with a|a
    · subst m
      change A (gramTape hb (Y z.1.2) z.2)=C z
      have EQ : r102MarkedGaussianThermalGain Γ hb K (Y z.1.2)
          (fun i : Fin d=>z.2 i.val) l F =
          F (gramPanel hb (fun i : Fin d=>z.2 i.val)) *
            ∏ i : Fin d,fieldPower Γ hb (Finset.univ.filter (fun a : Fin 0=>l a=i)).card
              (r102MarkedBiasShift β K ((z.2 i.val).2,gramRadius (z.2 i.val),Y z.1.2 (z.2 i.val))) := rfl
      unfold A C
      rw [EQ]
      simp only [r102MarkedBiasWord,Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,
        idle_power hg,Finset.prod_const_one,mul_one]
      congr 2
      funext p
      simp only [gramTape,panelRead,initialPins,Function.Embedding.coeFn_mk,gramBlocks,gramPanel,Fin.val_inj]
    have A₁ : panelRead (initialPins d) (gramTape hb (Y z.1.2) z.2).1 =
        gramPanel hb (fun i : Fin d=>z.2 i.val) := by
      funext p
      simp only [gramTape,panelRead,initialPins,Function.Embedding.coeFn_mk,gramBlocks,gramPanel,Fin.val_inj]
    have A₂ (i : Fin d) : pinnedBias hb ((initialPins d) i) (gramTape hb (Y z.1.2) z.2) =
        ((z.2 i.val).2,gramRadius (z.2 i.val),Y z.1.2 (z.2 i.val)) := by
      unfold pinnedBias gramTape
      dsimp only [initialPins,Function.Embedding.coeFn_mk]
      rw [a i.val]
      simp [gramBlocks]
    change A (gramTape hb (Y z.1.2) z.2)=C z
    unfold A C r102MarkedBiasWord r102MarkedGaussianThermalGain
    rw [A₁]
    simp_rw [A₂]
    rfl
  have k : Tame C := by
    have q : Measurable C := r102_moving_gain_meas hg hb K
      (fun z : Reach T P => Y z.1.2) (fun z => jHead d z.2)
      ((j_head_meas d).comp measurable_snd)
      (fun i=>h.comp (show Measurable (fun z : Reach T P=>(z.1.2,z.2 i.val)) by fun_prop)) l F
    exact ⟨q,‖F‖,fun z=>r102_marked_gaussian_gain_cap hg hb K (Y z.1.2) l F _⟩
  have t := kernel_tame κ k
  have i := tame_int (μ:=r102MarkedSuccessorMeasure hg hb K B ξ μ h) k
  rw [r102MarkedSuccessorLaw,ProbabilityMeasure.coe_mk,
    integral_map (f:=A) (reached_meas T hb h).aemeasurable tA.1.aestronglyMeasurable]
  change (∫ z,f z ∂r102MarkedSuccessorMeasure hg hb K B ξ μ h)=_
  rw [integral_congr_ae fC]
  unfold r102MarkedSuccessorMeasure at i ⊢
  rw [Measure.integral_compProd i,integral_prod _ (tame_int t)]
  apply integral_congr_ae
  filter_upwards [v] with ω w
  apply integral_congr_ae
  filter_upwards [r102_marked_usable_signed_weight hg hb K B hB w] with g u
  have x := r102_marked_successor_on_valid hg hb K B h ω g u
  change (∫ z,r102MarkedGaussianThermalGain Γ hb K (Y g) (fun i : Fin d=>z i.val) l F
    ∂iidStream (r102MarkedDrawnKernel hg hb K B h (ω,g)))=_
  have hm : Measurable (Y g) := h.comp (measurable_const.prodMk measurable_id)
  rw [←integral_map (φ:=fun z : GramSample=>fun i : Fin d=>z i.val)
    (Measurable.of_eval fun _=>measurable_pi_apply _).aemeasurable
    (r102_marked_gaussian_gain_meas hg hb K hm l F).aestronglyMeasurable,head_projection,x]
  exact r102_marked_successor_panel_normalization hb K B u l F

end SK
end

/- SKR102MarkedSuccessorCylinders.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 650000
variable {Γ β : ℝ} {hb : 0<β} {d m n : ℕ} {M : ℕ→ℕ}
variable {ρ : ProbabilityMeasure CloneRetained} {π : ProbabilityMeasure BiasTape}

theorem r102_marked_pad_word (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (r : Fin d ↪ ℕ) (l : Fin m → Fin d)
    (u : ∀ i, r i < n) (y : BiasTape) :
    r102MarkedBiasWord Γ hb K r l y =
      r102MarkedBiasWord Γ hb K (initialPins n) (fun a => ⟨r (l a),u _⟩) y := by
  let e : Fin d → Fin n := fun i => ⟨r i,u i⟩
  have b : Function.Injective e := fun _ _ q => r.injective (congrArg Fin.val q)
  let g (i : Fin n) := fieldPower Γ hb (Finset.univ.filter (fun a => e (l a) = i)).card
    (r102MarkedBiasShift β K (pinnedBias hb i.val y))
  change _ = ∏ i, g i
  have z : ∏ i ∈ Finset.univ.image e, g i = ∏ i, g i := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have a : Finset.univ.filter (fun a => e (l a) = i) = ∅ := by
      ext t
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun v => hi (Finset.mem_image.mpr ⟨l t,Finset.mem_univ _,v.2⟩)
    unfold g
    rw [a,Finset.card_empty,idle_power hg]
  rw [← z,Finset.prod_image b.injOn]
  unfold r102MarkedBiasWord g
  simp only [b.eq_iff]
  rfl

def r102MarkedInitialResponses (Γ : ℝ) (hb : 0 < β) (K : Kern) (ρ : ProbabilityMeasure CloneRetained)
    (π : ProbabilityMeasure BiasTape) :=
  ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
    (∫ x, finiteSiteTest F (markedRead (initialPins d) l x) ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins d) u.1) * r102MarkedBiasWord Γ hb K (initialPins d) l u ∂π.toMeasure

theorem r102_marked_initial_unscaled (K : Kern) (v : r102MarkedInitialResponses Γ hb K ρ π) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins d) x.1) * labelMoment true (cloneGlobalMomentKey (initialPins d) l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins d) u.1) * r102MarkedBiasWord Γ hb K (initialPins d) l u ∂π.toMeasure := by
  let c := ‖F‖+1
  have p : 0 < c := by unfold c;positivity
  let G := c⁻¹ • F
  have b (B : PinPanel d) : |G B| ≤ 1 := by
    change |c⁻¹ * F B| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
    rw [← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have a := v d m l G b
  change (∫ x, c⁻¹ * F (panelRead (initialPins d) x.1) * labelMoment true (cloneGlobalMomentKey (initialPins d) l) x
     ∂ρ.toMeasure) = ∫ u, c⁻¹ * F (panelRead (initialPins d) u.1) *
       r102MarkedBiasWord Γ hb K (initialPins d) l u ∂π.toMeasure at a
  simp only [mul_assoc,integral_const_mul] at a
  exact mul_left_cancel₀ (inv_ne_zero p.ne') a

theorem r102_marked_initial_padded (hg : 0 ≤ Γ) (K : Kern) (v : r102MarkedInitialResponses Γ hb K ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel n →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins n) x.1) * labelMoment true (cloneGlobalMomentKey r l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins n) u.1) * r102MarkedBiasWord Γ hb K r l u ∂π.toMeasure := by
  let N := n + Finset.univ.sup r + 1
  have p : n ≤ N := by unfold N;omega
  have u (i : Fin d) : r i < N := by
    have : r i ≤ Finset.univ.sup r := Finset.le_sup (f:=r) (Finset.mem_univ _)
    unfold N;omega
  simp_rw [r102_marked_pad_word hg hb K r l u]
  exact r102_marked_initial_unscaled K v (fun a => ⟨r (l a),u _⟩) (projectPanel p F)

theorem r102_marked_empty_label (hg : 0≤Γ) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) (F : PinPanel n →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins n) x.1) *
      labelMoment true (cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0)) x
      ∂ρ.toMeasure) = ∫ x, F (panelRead (initialPins n) x.1) ∂ρ.toMeasure := by
  let l := (Fin.elim0 : Fin 0 → Fin n)
  let r := initialPins n
  have u := clone_primal_marked_mark_test_limit hρ ((finiteSiteTest F).continuous.comp (marked_continuous r l))
    (pair_tame (f:=finiteSiteTest F) (r:=markedRead r l) (weight_tame (finiteSiteTest F)) (marked_continuous r l).measurable)
  let G : MarkedPanel n →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => F x.1) (F.continuous.comp continuous_fst) ‖F‖ (fun _ => F.norm_coe_le_norm _)
  have w := clone_primal_marked_mark_test_limit hρ (G.continuous.comp (marked_continuous r l))
    (pair_tame (f:=G) (r:=markedRead r l) (weight_tame G) (marked_continuous r l).measurable)
  have e := tendsto_nhds_unique u (w.congr (by
    intro k
    change (∫ x, G (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 K (lastSpin (M k))).toMeasure) =
      ∫ x, finiteSiteTest F (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 K (lastSpin (M k))).toMeasure
    rw [clone_primal_marked_read_marked_finite K hg hb _ r l (weight_tame G),
        clone_primal_marked_read_marked_finite K hg hb _ r l (weight_tame (finiteSiteTest F))]
    simp [finiteSiteTest,G,panelMoment,originalRead,cloneOriginalSiteMoment]))
  have z : cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0) =
      cloneGlobalMomentKey r l := by
    unfold cloneGlobalMomentKey
    congr 1
    exact Subsingleton.elim _ _
  rw [z]
  exact e
theorem r102_marked_initial_marginal (hg : 0≤Γ) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) (v : r102MarkedInitialResponses Γ hb K ρ π) :
    π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  have u := ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable
    (μ:=ρ.toMeasure.map Prod.fst)
  rw [integral_map (f:=fun A => panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable u,
      integral_map (f:=fun A => panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable
        ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable]
  have e := r102_marked_initial_padded hg K v (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0) (panelWeight F n)
  rw [r102_marked_empty_label hg K hρ] at e
  simpa only [r102MarkedBiasWord,Finset.univ_eq_empty,Finset.prod_empty,mul_one,Function.comp_apply] using e

theorem r102_marked_initial_cylinder (hg : 0≤Γ) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ)) (v : r102MarkedInitialResponses Γ hb K ρ π) :
    r102MarkedCylinderBias Γ hb K ρ π :=
  ⟨r102_marked_initial_marginal hg K hρ v,fun _ _ _ => r102_marked_initial_padded hg K v⟩


end SK
end

/- SKR102MarkedSuccessorSearch.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 700000

variable {Γ β : ℝ} {hb : 0<β}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {Y : P→GramPoint→ℝ}

theorem r102_marked_fixed_weight_hit_bound (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (h : Measurable (Function.uncurry Y)) (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (ω : ProbabilityMeasure GramPoint) (g : P)
    (u : usableWeight ω.toMeasure (r102MarkedScaledWeight Γ hb K B (Y g)))
    (u₀ : usableWeight ω.toMeasure (rowW Γ hb Y g)) (j i n : ℕ)
    (w : Integrable (chargeAverage Γ hb ω.toMeasure Y (shrinkPin n) g) ω.toMeasure) :
    letI := weight_normalized u
    (∫ z,incCost Y g (z j) (z (localIndex j i n z))
      ∂iidStream (weightedDraw ω.toMeasure (r102MarkedScaledWeight Γ hb K B (Y g))))≤
      Real.exp (8*B)*(∫ b,chargeAverage Γ hb ω.toMeasure Y (shrinkPin n) g b ∂ω.toMeasure) := by
  have := weight_normalized u
  let W := r102MarkedScaledWeight Γ hb K B (Y g)
  let L := iidStream (weightedDraw ω.toMeasure W)
  let Q := fun b=>∫ z,hitCost Y g n (b,z) ∂L
  have vp (b) : 0<W b := mul_pos (Real.exp_pos _)
    (r102_marked_cavity_weight_positive hg hb K b.2 (gramRadius b) (Y g b))
  have v : Tame Q := tame_avg (hit_cost_tame h g n) L
  have z : Integrable (fun b=>W b*Q b) ω.toMeasure := by
    obtain ⟨m,C,c⟩ := v
    exact (u.2.1.mul_const C).mono' (u.1.mul m).aestronglyMeasurable (.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (vp x)]
      exact mul_le_mul_of_nonneg_left (c x) (vp x).le)
  rw [lane_cost h,weight_integral u]
  apply (div_le_self (integral_nonneg fun b=>mul_nonneg (vp b).le
    (integral_nonneg fun y=>show 0≤hitCost Y g n (b,y) by
      unfold hitCost firstPay;split;exact (cost_bound ..).1;exact le_rfl)) (weight_mass u)).trans
  rw [←integral_const_mul]
  apply integral_mono_ae z (w.const_mul _)
  filter_upwards [Measure.support_mem_ae] with b a
  let V := Metric.ball b (shrinkPin n)
  have p := ENNReal.toReal_pos ((Measure.mem_support_iff_forall b).mp a _
    (Metric.ball_mem_nhds b (shrinkPin_pos n))).ne' (measure_ne_top _ _)
  have q := weighted_lane u Metric.isOpen_ball.measurableSet p (increment_tame h g b)
    (fun c=>(cost_bound ..).1)
  have pb (b) : W b ≤ Real.exp (4*B)*rowW Γ hb Y g b := by
    change Real.exp (2*B)*r102MarkedCavityWeight Γ hb K b.2 (gramRadius b) (Y g b)≤
      Real.exp (4*B)*cavityW Γ hb b.2 (gramRadius b) (Y g b)
    have e := mul_le_mul_of_nonneg_left
      (r102_marked_cavity_weight_majorize hg hb K b.2 (gramRadius b) (Y g b) B hB)
      (Real.exp_pos (2*B)).le
    rwa [←mul_assoc,←Real.exp_add,show 2*B+2*B=4*B by ring] at e
  let Z := fun c=>rowW Γ hb Y g c*incCost Y g b c
  have zn (c) : 0≤Z c := mul_nonneg (rowW_pos hg hb ..).le (cost_bound ..).1
  have intV {U : GramPoint→ℝ} (iU : Integrable U ω.toMeasure) (uU : Measurable U)
      : Integrable (fun c=>U c*incCost Y g b c) (ω.toMeasure.restrict V) := by
    apply Integrable.integrableOn
    exact (iU.norm).mono' (uU.mul (increment_tame h g b).1).aestronglyMeasurable (.of_forall fun x=>by
      rw [norm_mul,Real.norm_eq_abs (incCost Y g b x),abs_of_nonneg (cost_bound ..).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (cost_bound ..).2)
  have bd : (∫ c in V,W c*incCost Y g b c ∂ω.toMeasure)≤
      Real.exp (4*B)*(∫ c in V,Z c ∂ω.toMeasure) := by
    rw [←integral_const_mul]
    exact integral_mono (intV u.2.1 u.1) ((intV u₀.2.1 u₀.1).const_mul _)
      (fun c=>by exact (mul_le_mul_of_nonneg_right (pb c) (cost_bound ..).1).trans_eq (mul_assoc ..))
  have znon : 0≤∫ c in V,Z c ∂ω.toMeasure := integral_nonneg zn
  have hq := q.trans (div_le_div_of_nonneg_right bd p.le)
  change W b*Q b≤_
  refine (mul_le_mul_of_nonneg_left hq (vp b).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (pb b) (div_nonneg (mul_nonneg (Real.exp_pos _).le znon) p.le)).trans_eq ?_
  unfold chargeAverage pairCharge
  rw [integral_const_mul]
  unfold Z V Measure.real
  rw [show Real.exp (8*B)=Real.exp (4*B)*Real.exp (4*B) by rw [←Real.exp_add];congr 2;ring]
  ring

theorem r102_marked_search_L1 (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (v : ∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ Y) (j i n : ℕ) :
    (∫ z,searchError (ProbabilityMeasure GramPoint) Y j i n z
      ∂r102MarkedSuccessorMeasure hg hb K B ξ μ h)≤
      Real.exp (8*B)*(shrinkPin n*scanConstant β) := by
  let S := streamKernel (r102MarkedDrawnKernel hg hb K B h)
  have b := search_error_tame (ProbabilityMeasure GramPoint) h j i n
  have t := kernel_tame S b
  have c := tame_int (μ:=r102MarkedSuccessorMeasure hg hb K B ξ μ h) b
  unfold r102MarkedSuccessorMeasure at c ⊢
  rw [Measure.integral_compProd c,integral_prod _ (tame_int t)]
  refine integrate_upper (B:=Real.exp (8*B)*(shrinkPin n*scanConstant β))
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (shrinkPin_pos n).le (by unfold scanConstant;positivity))) ?_
  filter_upwards [v] with ω f
  obtain ⟨w,r⟩ := charge_average_bound hg f (shrinkPin_pos n)
  have m := tame_int (μ:=μ) (pair_tame (r:=fun g=>(ω,g)) t (measurable_const.prodMk measurable_id))
  refine le_trans (integral_mono_ae m (w.integral_prod_left.const_mul (Real.exp (8*B))) ?_) ?_
  · filter_upwards [r102_marked_usable_signed_weight hg hb K B hB f,(field_mass_control hg f).2,w.prod_right_ae]
      with g u u₀ y
    have q := r102_marked_fixed_weight_hit_bound hg hb K h B hB ω g u u₀ j i n y
    change (∫ z,incCost Y g (z j) (z (localIndex j i n z))
      ∂Measure.infinitePi (fun _ : ℕ=>r102MarkedDrawnKernel hg hb K B h (ω,g)))≤_
    rw [r102_marked_successor_on_valid hg hb K B h ω g u]
    exact q
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left r (Real.exp_pos _).le

theorem r102_marked_bias_hit_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern) (B : ℝ)
    (h : Measurable (Function.uncurry Y)) (hB : ∀ t : History 1,|localMark β K t|≤B)
    (v : ∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ Y) :
    ∀ᵐ z ∂r102MarkedSuccessorMeasure hg hb K B ξ μ h,∀ j i,
      Tendsto (fun n=>Y z.1.2 (z.2 (localIndex j i n z.2))) atTop (𝓝 (Y z.1.2 (z.2 j))) := by
  refine ae_all_iff.mpr fun j=>ae_all_iff.mpr fun i=>?_
  have k (n) := search_error_tame (ProbabilityMeasure GramPoint) h j i n
  have a (n) (z) : 0≤searchError (ProbabilityMeasure GramPoint) Y j i n z := (cost_bound ..).1
  have s := Summable.of_nonneg_of_le (fun n=>integral_nonneg (a n))
    (r102_marked_search_L1 hg hb K B h hB v j i)
    ((shrinkPin_sum.mul_right (scanConstant β)).mul_left (Real.exp (8*B)))
  filter_upwards [summable_hits k a s] with z g
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [g.eventually (gt_mem_nhds (lt_min zero_lt_one e))] with n hn
  change min _ _ < min (1:ℝ) ε at hn
  rw [Real.dist_eq,abs_sub_comm]
  rcases min_lt_iff.mp hn with l|l
  · exact (l.not_ge (min_le_left ..)).elim
  exact l.trans_le (min_le_right ..)

end SK
end

/- SKR102MarkedActualThermalWords.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 800000

variable {Γ β : ℝ} {hb : 0<β} {d : ℕ} {M : ℕ→ℕ}
variable {ρ : ProbabilityMeasure CloneRetained} {π : ProbabilityMeasure BiasTape}

theorem r102_marked_empty_initial_marginal (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (v : ∀ d (F : PinPanel d→ᵇ ℝ), (∀ A,|F A|≤1) →
      (∫ x,finiteSiteTest F (markedRead (initialPins d) (Fin.elim0 : Fin 0→Fin d) x) ∂ρ.toMeasure) =
        ∫ u,F (panelRead (initialPins d) u.1) *
          r102MarkedBiasWord Γ hb K (initialPins d) (Fin.elim0 : Fin 0→Fin d) u ∂π.toMeasure) :
    π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
  have a (D : ℕ) (F : PinPanel D→ᵇ ℝ) :
      (∫ x,F (panelRead (initialPins D) x.1) ∂ρ.toMeasure) =
        ∫ u,F (panelRead (initialPins D) u.1) ∂π.toMeasure := by
    let c := ‖F‖+1
    have hc : 0<c := by unfold c;positivity
    let G := c⁻¹ • F
    have b (B : PinPanel D) : |G B|≤1 := by
      change |c⁻¹*F B|≤1
      rw [abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one,←Real.norm_eq_abs]
      exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
    have e := v D G b
    have z : cloneGlobalMomentKey (initialPins D) (Fin.elim0 : Fin 0→Fin D) =
        cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0→Fin 0) := by
      unfold cloneGlobalMomentKey
      congr 1
      exact Subsingleton.elim _ _
    change (∫ x,G (panelRead (initialPins D) x.1)*
      labelMoment true (cloneGlobalMomentKey (initialPins D) (Fin.elim0 : Fin 0→Fin D)) x ∂ρ.toMeasure) = _
      at e
    rw [z,r102_marked_empty_label hg K hρ G] at e
    simp only [r102MarkedBiasWord,Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,
      idle_power hg,Finset.prod_const_one,mul_one] at e
    change (∫ x,c⁻¹*F (panelRead (initialPins D) x.1) ∂ρ.toMeasure) =
      ∫ u,c⁻¹*F (panelRead (initialPins D) u.1) ∂π.toMeasure at e
    simp only [integral_const_mul] at e
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') e
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  rw [integral_map (f:=fun A=>panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable
    ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable,
    integral_map (f:=fun A=>panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable
    ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable]
  exact a n (panelWeight F n)

theorem r102_marked_genuine_posterior_of_frame (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j)))
    (hr : ∀ᵐ A ∂ρ.toMeasure.map Prod.fst,frameRegular hb A) :
    ∃ π : ProbabilityMeasure BiasTape, r102MarkedCylinderBias Γ hb K ρ π ∧
      ∀ᵐ u ∂π.toMeasure, scanGood hb (physicalSearch hb) u := by
  obtain ⟨ξ,μ,Y,h,v,w⟩ := r102_marked_original_field_from_retained hg hb K hn hρ hs
  obtain ⟨B,hB⟩ := (local_tilt_tame β K 1).2
  let π := r102MarkedSuccessorLaw hg hb K B ξ μ.toMeasure h
  have m₀ : π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
    apply r102_marked_empty_initial_marginal hg hb K hρ
    intro d F b
    rw [r102_marked_joint_read hg hb K B h hB v _ _ (.of_forall fun _=>Or.inl rfl)]
    exact w d 0 (initialPins d) (Fin.elim0 : Fin 0→Fin d) F b
  have hrπ : ∀ᵐ A ∂π.toMeasure.map Prod.fst,frameRegular hb A := by
    rw [m₀]
    exact hr
  have hrTape := ae_of_ae_map measurable_fst.aemeasurable hrπ
  have hrReach := ae_of_ae_map (reached_meas (ProbabilityMeasure GramPoint) hb h).aemeasurable hrTape
  have dGram : ∀ᵐ z ∂r102MarkedSuccessorMeasure hg hb K B ξ μ.toMeasure h,decodedGram hb z.2 := by
    filter_upwards [r102_marked_successor_return hg hb K B h,hrReach] with z a b
    exact a.2 b
  have vπ : r102MarkedInitialResponses Γ hb K ρ π := by
    intro d m l F b
    rw [r102_marked_joint_read hg hb K B h hB v l F (dGram.mono fun _ a=>Or.inr a)]
    exact w d m (initialPins d) l F b
  have cyl := r102_marked_initial_cylinder hg K hρ vπ
  have scan : ∀ᵐ u ∂π.toMeasure, scanGood hb (physicalSearch hb) u := by
    unfold π r102MarkedSuccessorLaw
    rw [ProbabilityMeasure.coe_mk,ae_map_iff (reached_meas (ProbabilityMeasure GramPoint) hb h).aemeasurable
      (scan_meas hb)]
    filter_upwards [r102_marked_bias_hit_limit hg hb K B h hB v,
      r102_marked_successor_return hg hb K B h,dGram] with z b s d
    exact scan_convergence (Y:=Y z.1.2) d s.1 b
  exact ⟨π,cyl,scan⟩

theorem r102_marked_actual_thermal_words_of_frame (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hs : ∀ᵐ x ∂ρ.toMeasure,∀ i j : ℕ,i≠j→x.1 (i,j)=cloneStaticProjection hb (x.1 (i,j)))
    (hr : ∀ᵐ A ∂ρ.toMeasure.map Prod.fst,frameRegular hb A) :
    ∀ j,R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j := by
  obtain ⟨π,cyl,scan⟩ := r102_marked_genuine_posterior_of_frame hg hb K hn hρ hs hr
  intro j
  filter_upwards [r102_marked_posterior_identification hg K cyl scan] with x a
  refine ⟨commonBias π x.1 j,fun d n=>physicalSearch hb j d n x.1,?_⟩
  intro d hd
  exact a j d

/-- Exact common thermal moments of the same actual fixed positive
marked retained law, using its already-required marked clock+RP frame.
The common scalar bias is made in the proof. -/
theorem r102_marked_actual_thermal_words (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) :
    ∀ j,R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j := by
  have hn' : Tendsto (fun k=>M k+1) atTop atTop := tendsto_atTop_mono (fun _=>Nat.le_succ _) hn
  have hr := clone_primal_marked_dual_regular
    (hg:=hg) (hb:=hb) (K:=K) (N:=fun k=>M k+1) (i:=fun k=>lastSpin (M k)) hRP hn' hρ H hClock
  refine r102_marked_actual_thermal_words_of_frame hg hb K hn hρ
    (hClock.mono fun _ h=>h.offdiagonal) ?_
  rw [ae_map_iff measurable_fst.aemeasurable (frame_meas hb)]
  filter_upwards [hr] with x q
  exact fun j=>(q j).2

end SK
end

/- SKR102ActualMarkedRetainedSiteRelabel.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade
set_option maxHeartbeats 400000
variable {Γ β : ℝ} {n : ℕ}

/-- Actual real sampled histories with one same-mark site permutation,
including the complete tested retained table, not only one fixed word. -/
theorem r102_marked_retained_actual_relabel (e : Equiv.Perm (Fin n))
    (β : ℝ) (i : Fin n) (p : ℕ→History n) :
    cloneRetainedActual β (e i) (cloneSiteReplicaEquiv e p) = cloneRetainedActual β i p := by
  apply Prod.ext
  · exact clone_site_overlap_panel_invariant e β p
  · funext k
    apply Prod.ext
    · apply Subtype.ext
      exact clone_site_original_site_moment_rename e β k.2 p i
    · apply Subtype.ext
      change clone_original_actual_empirical_moment β k.2 (cloneSiteReplicaEquiv e p) =
        clone_original_actual_empirical_moment β k.2 p
      unfold clone_original_actual_empirical_moment
      congr 1
      apply Fintype.sum_equiv e.symm
      intro j
      have z := clone_site_original_site_moment_rename e β k.2 p (e.symm j)
      rwa [e.apply_symm_apply] at z

theorem r102_marked_site_stream_relabel (hg : 0≤Γ) (hb : 0<β) (e : Equiv.Perm (Fin n))
    (a : ℝ) (K : Kern) (g : Sample n) :
    MeasurePreserving (cloneSiteReplicaEquiv (R:=ℕ) e) (cloneOriginalInfinite Γ β a K g)
      (cloneOriginalInfinite Γ β a K (cloneSiteSampleEquiv e g)) := by
  have := clone_panel_marked_probability hg hb a K g
  refine ⟨(cloneSiteReplicaEquiv (R:=ℕ) e).measurable,?_⟩
  unfold cloneOriginalInfinite
  change (Measure.infinitePi (fun _ : ℕ=>clonePanelMarked Γ β a K g)).map
      (fun (x : ℕ→History n) i=>cloneSiteHistoryEquiv e (x i))=_
  rw [Measure.infinitePi_map_pi _ (fun _=>(cloneSiteHistoryEquiv e).measurable)]
  simp only [(clone_site_marked_preserving e Γ β a K g).map_eq]

/-- The actual annealed retained law has the full same-K site symmetry.
Thus the exact last-site cavity formalization can be used for any
chosen sequence of genuine sites, without replacing the disorder law. -/
theorem r102_actual_marked_retained_site_equal (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (K : Kern) (i j : Fin n) :
    cloneRetainedLaw hg hb a K i = cloneRetainedLaw hg hb a K j := by
  let e := Equiv.swap i j
  suffices E : cloneRetainedLaw hg hb a K (e i)=cloneRetainedLaw hg hb a K i by
    simpa [e,Equiv.swap_apply_left] using E.symm
  apply Subtype.ext
  change (cloneRetainedLaw hg hb a K (e i)).toMeasure = (cloneRetainedLaw hg hb a K i).toMeasure
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let κ := cloneOriginalInfiniteKernel hg hb a K (n:=n)
  have t (i' : Fin n) : Tame (fun p=>F (cloneRetainedActual β i' p)) :=
    ⟨F.continuous.measurable.comp (clone_retained_actual_meas β i'),‖F‖,
      fun p=>(Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm (cloneRetainedActual β i' p))⟩
  change (∫ p,F p ∂((κ ∘ₘ disorder n).map (cloneRetainedActual β (e i)))) =
      ∫ p,F p ∂((κ ∘ₘ disorder n).map (cloneRetainedActual β i))
  rw [integral_map (clone_retained_actual_meas β (e i)).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (clone_retained_actual_meas β i).aemeasurable F.continuous.aestronglyMeasurable,
    clone_integral_markov_comp (disorder n) κ (t (e i)),clone_integral_markov_comp (disorder n) κ (t i)]
  rw [←(clone_site_disorder e).integral_comp'
    (fun g=>∫ p,F (cloneRetainedActual β (e i) p) ∂κ g)]
  apply integral_congr_ae
  filter_upwards with g
  change (∫ p,F (cloneRetainedActual β (e i) p) ∂cloneOriginalInfinite Γ β a K (cloneSiteSampleEquiv e g)) =
    ∫ p,F (cloneRetainedActual β i p) ∂cloneOriginalInfinite Γ β a K g
  rw [←(r102_marked_site_stream_relabel hg hb e a K g).integral_comp'
    (fun p=>F (cloneRetainedActual β (e i) p))]
  simp only [r102_marked_retained_actual_relabel]

end SK
end

/- SKR102MarkedThermalWordsAnyPhysicalSite.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {ρ : ProbabilityMeasure CloneRetained}

private theorem r102_marked_site_size_cast {n m : ℕ} (e : n=m) (j : Fin n)
    (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    cloneRetainedLaw hg hb 0 K j = cloneRetainedLaw hg hb 0 K (Fin.cast e j) := by
  cases e
  rfl

/-- Site exchange is the exact finite original annealed measure
identity, not a replacement selected law. The common scalar τ
therefore applies to the same retained law of any actual site. -/
theorem r102_marked_actual_thermal_words_any_site (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) :
    ∀ j,R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j := by
  let M := fun k=>N k-1
  have hM : Tendsto M atTop atTop := (tendsto_sub_atTop_nat 1).comp hN
  have E (k) : M k+1=N k := by
    unfold M
    have e := Fin.pos (i k)
    omega
  have Hsame (k) : cloneRetainedLaw hg hb 0 K (lastSpin (M k)) =
      cloneRetainedLaw hg hb 0 K (i k) :=
    (r102_marked_site_size_cast (E k) (lastSpin (M k)) hg hb K).trans
      (r102_actual_marked_retained_site_equal hg hb 0 K _ _)
  exact r102_marked_actual_thermal_words hg hb K hM (hρ.congr fun k=>(Hsame k).symm) hRP H hClock

end SK
end

/- Joint20.lean -/
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade SKPressureContact

variable {Γ β : ℝ} {M : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}
set_option maxHeartbeats 800000

/-- One marked posterior over the original block marginal. One exceptional
set works for all replica indices, arities, injections and words. -/
theorem r102_marked_shared_restore (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hn : Tendsto M atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) :
    ∃ π : ProbabilityMeasure BiasTape, r102MarkedCylinderBias Γ hb K ρ π ∧
      ∀ᵐ x ∂ρ.toMeasure,
        (∀ d m (r : Fin d ↪ ℕ) (l : Fin m→Fin d),
          restoredMean ρ x (cloneGlobalMomentKey r l) =
            posteriorValue π (r102MarkedBiasWord Γ hb K r l) x.1) ∧
        ∀ j d,
          Tendsto (fun n=>panelRead (physicalSearch hb j d n x.1) x.1)
            atTop (𝓝 (physicalSplit hb x j d)) ∧
          ∀ m (l : Fin m→Fin d), Tendsto
            (fun n=>restoredMean ρ x (cloneGlobalMomentKey (physicalSearch hb j d n x.1) l))
            atTop (𝓝 (∫ y, r102MarkedSameBiasPower Γ hb K x.1 j l y
              ∂(commonBias π x.1 j).toMeasure)) := by
  have hn' : Tendsto (fun k=>M k+1) atTop atTop :=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) hn
  have hr := clone_primal_marked_dual_regular (hg:=hg) (hb:=hb) (K:=K)
    (N:=fun k=>M k+1) (i:=fun k=>lastSpin (M k)) hRP hn' hρ H hClock
  have frame : ∀ᵐ A ∂ρ.toMeasure.map Prod.fst,frameRegular hb A := by
    rw [ae_map_iff measurable_fst.aemeasurable (frame_meas hb)]
    filter_upwards [hr] with x q
    exact fun j=>(q j).2
  obtain ⟨π,c,s⟩ := r102_marked_genuine_posterior_of_frame hg hb K hn hρ
    (hClock.mono fun _ h=>h.offdiagonal) frame
  exact ⟨π,c,(r102_marked_all_bias_conditional hg K c).and
    (r102_marked_posterior_identification hg K c s)⟩

namespace Slab19
variable {hg : 0<Γ} {hb : 0<β} {u w α : ℝ} {C : ℝ→ℝ} {D : Kern}

theorem Sampled.thermal (s : Sampled hg hb u w α) (S : RayPhysicalStatic Γ β s.mark) :
    ∀ j,R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j := by
  obtain ⟨H,_,_,_,_,r⟩ := s.clock S
  exact r102_marked_actual_thermal_words hg.le hb s.mark s.mono.tendsto_atTop
    s.weak s.rp (fun _ _=>H) r

/-- The posterior over the block marginal of the chosen physical sample. -/
theorem Sampled.shared_restore (s : Sampled hg hb u w α) (S : RayPhysicalStatic Γ β s.mark) :
    ∃ π : ProbabilityMeasure BiasTape, r102MarkedCylinderBias Γ hb s.mark s.ρ π ∧
      ∀ᵐ x ∂s.ρ.toMeasure,
        (∀ d m (r : Fin d ↪ ℕ) (l : Fin m→Fin d),
          restoredMean s.ρ x (cloneGlobalMomentKey r l) =
            posteriorValue π (r102MarkedBiasWord Γ hb s.mark r l) x.1) ∧
        ∀ j d,
          Tendsto (fun n=>panelRead (physicalSearch hb j d n x.1) x.1)
            atTop (𝓝 (physicalSplit hb x j d)) ∧
          ∀ m (l : Fin m→Fin d), Tendsto
            (fun n=>restoredMean s.ρ x (cloneGlobalMomentKey (physicalSearch hb j d n x.1) l))
            atTop (𝓝 (∫ y, r102MarkedSameBiasPower Γ hb s.mark x.1 j l y
              ∂(commonBias π x.1 j).toMeasure)) := by
  obtain ⟨H,_,_,_,_,r⟩ := s.clock S
  exact r102_marked_shared_restore hg.le hb s.mark s.mono.tendsto_atTop
    s.weak s.rp (fun _ _=>H) r

/-- Same corrected field and same optimizer through the support, slope and
top estimates at one fixed positive marking. -/
theorem Sampled.quantitative_of_static (s : Sampled hg hb u w α) (hu : 0<u)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1)
    (sm : (∫ t in 0..β,C t)*(β*(2/β^2*(u+α))) < (1-(∫ t in 0..β,C t))^2)
    (static : RayPhysicalStatic Γ β s.mark) :
    let χ := ∫ t in 0..β,C t
    ∃ Y∈optimizerSet β (physicalF Γ β) s.mark,
      let X := shiftedMark (β^2/4) s.mark Y
      diagonalTube Γ β s.mark Y ∧
      (∀ x∈s.ρ.toMeasure.support,∀ l,x.1 (l,l)=Y) ∧
      β*‖Y-D‖^2 ≤ χ*(β*(2/β^2*(u+α)))/(1-χ) ∧
      ∃ (H : ℝ→ℝ) (ν : ProbabilityMeasure ↥Band) (z : ↥Band) (U : ℝ),
        RayClock β H Y 1 ∧ AdmissibleTop hb Y ν.toMeasure z ∧
        continuumPrice Γ β X ν.toMeasure=physicalF Γ β X ∧
        z.val=0 ∧ 0≤U ∧ U<1 ∧
        ∀ y, β*deriv (printedTerminalMean Γ β X z.val) y ≤ U := by
  exact s.quantitative hu ref base χ1 sm static (s.thermal static 0)

theorem secant_of_cofinal_static (hg : 0<Γ) (hb : 0<β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1)
    (samples : ∀ w>0, ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ᶠ α : ℝ in 𝓝[>] 0,
      ∃ s : Sampled hg hb u w α, RayPhysicalStatic Γ β s.mark) :
    SecantUpper Γ hb D := by
  apply secant_of_cofinal_samples hg hb ref base χ1
  intro w hw
  refine (samples w hw).mono fun u h => h.mono fun α v=>?_
  obtain ⟨s,S⟩ := v
  exact ⟨s,S,0,s.thermal S 0⟩

theorem secant_of_oscillator_static (hg : 0<Γ) (hb : 0<β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1)
    (fixed : ∀ (a f : ℕ→ℝ), (∀ k,0<a k) → (∀ k,0<f k) → Summable a →
      RayPhysicalStatic Γ β (∑' k,a k • probeMark hb (f k))) :
    SecantUpper Γ hb D := by
  apply secant_of_cofinal_static hg hb ref base χ1
  intro w hw
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with α ha
  let s := sample hg hb (show 0<u from hu) hw (show 0<α from ha)
  obtain ⟨a,f,_,_,p,q,r,_,e⟩ := marked_series hb hw (show 0<u from hu) s.harm
  exact ⟨s,by simpa only [e,Sampled.mark] using fixed a f p q r⟩

end Slab19
end SK
end
