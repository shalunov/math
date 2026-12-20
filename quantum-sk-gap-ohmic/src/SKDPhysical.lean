module
public import SKDDeleted

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKDTight

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem bare_compact (a : atLastSite hg hb M ν ρ η) (d : ℕ) :
    IsCompact (closure (Set.range (fun k => barePanelLaw hg hb (M k) d))) := by
  let D := fun k => cloneRetainedLaw hg hb 0 0 (lastSpin (M k))
  let V := fun k => (D k).map (marked_proj_cont d).measurable.aemeasurable
  have t : Tendsto V atTop (𝓝 (ρ.map (marked_proj_cont d).measurable.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous D ρ a.2.1.1.2 (marked_proj_cont d)
  have j := isTightMeasureSet_of_isCompact_closure
    (t.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
  apply isCompact_closure_of_isTightMeasureSet
  have y : IsTightMeasureSet {(barePanelLaw hg hb 0 d).toMeasure} := isTightMeasureSet_singleton
  suffices b : IsTightMeasureSet {(barePanelLaw hg hb (M k) d).toMeasure | (k : ℕ) (_ : 0 < M k)} by
    apply (y.union b).subset
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    rcases Nat.eq_zero_or_pos (M k) with e|e
    · left;dsimp only;rw [e];exact Set.mem_singleton _
    exact Or.inr ⟨k,e,rfl⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at j ⊢
  intro ε e
  by_cases p : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => p.symm ▸ le_top⟩
  let c := Real.exp (-rowBudget d β)
  have u : 0 < c := Real.exp_pos _
  have h := ENNReal.toReal_pos e.ne' p
  obtain ⟨K,y,f⟩ := j (ENNReal.ofReal (c*ε.toReal)) (ENNReal.ofReal_pos.mpr (mul_pos u h))
  refine ⟨K,y,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have z := f _ ⟨V k,Set.mem_range_self _,rfl⟩
  change ((D k).toMeasure.map (markedProjection d)) Kᶜ ≤ _ at z
  have w := y.isClosed.measurableSet.compl
  rw [Measure.map_apply (marked_proj_cont d).measurable w,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_pos u h).le] at z
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) p).mp
  exact le_of_mul_le_mul_left ((bare_event_compare hg hb hk w).1.trans z) u

theorem common_deleted_subsequence (a : atLastSite hg hb M ν ρ η) :
    ∃ (φ : ℕ → ℕ) (Λ : ∀ d, ProbabilityMeasure (PinPanel d)), StrictMono φ ∧
      ∀ d, Tendsto (fun k => barePanelLaw hg hb (M (φ k)) d) atTop (𝓝 (Λ d)) := by
  let f (k d : ℕ) := barePanelLaw hg hb (M k) d
  have b := isCompact_univ_pi (fun d => bare_compact a d)
  obtain ⟨Λ,_,φ,h,t⟩ := b.tendsto_subseq (x:=f) (by
    intro k i _
    exact subset_closure (Set.mem_range_self k))
  exact ⟨φ,Λ,h,tendsto_pi_nhds.mp t⟩
end SKDTight

section SKDBath

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def beforePanel (β : ℝ) (n d : ℕ) (z : Sample n × (Fin d → Duo n 1)) : PinPanel d :=
  fun i => Rblock β (z.2 i.1).1 (z.2 i.2).1

theorem before_panel_meas (β : ℝ) (n d : ℕ) : Measurable (beforePanel β n d) :=
  measurable_pi_lambda _ fun i => (clone_panel_full_meas (n:=n) (R:=Fin d) β i.1 i.2).comp
    (f:=fun z : Sample n × (Fin d → Duo n 1) => fun i => (z.2 i).1) (by fun_prop)

def beforeLaw (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :=
  measuredPush (bathTuple hg hb n d) (before_panel_meas β n d)

theorem project_bath (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (d : ℕ) :
    (bathSample Γ β J d).map (fun z i => (z i).1) = iidPaths (deletedGibbs Γ β J) d := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have z : IsProbabilityMeasure (deletedGibbs Γ β J) := reweight_prob _ (bath_action_tame β J)
  have := pair_before_prob hg hb J
  have w : (unweightedPair Γ β J).map Prod.fst = deletedGibbs Γ β J := by
    simp [unweightedPair,Measure.map_fst_prod]
  have (i : Fin d) : SigmaFinite ((unweightedPair Γ β J).map Prod.fst) := by rw [w];infer_instance
  unfold bathSample iidPaths
  rw [Measure.pi_map_pi (f:=fun _ : Fin d => Prod.fst) (fun _ => measurable_fst.aemeasurable)]
  simp only [w]

theorem before_read (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ)
    {F : PinPanel d → ℝ} (b : Tame F) :
    (∫ A, F A ∂(beforeLaw hg hb n d).toMeasure) =
      ∫ J, ∫ z, F (clone_original_full_overlap_panel β z)
        ∂iidPaths (deletedGibbs Γ β J) d ∂disorder n := by
  rw [beforeLaw,measuredPush,ProbabilityMeasure.coe_mk,integral_map
    (before_panel_meas β n d).aemeasurable b.1.aestronglyMeasurable,bathTuple,
    Measure.integral_compProd (tame_int (pair_tame b (before_panel_meas β n d)))]
  apply integral_congr_ae
  filter_upwards with J
  have m : Measurable (clone_original_full_overlap_panel (n:=n) (R:=Fin d) β) :=
    measurable_pi_lambda _ fun _ => clone_panel_full_meas .. 
  rw [← project_bath hg hb J d, integral_map
    (f:=fun p => F (clone_original_full_overlap_panel β p))
    (show Measurable (fun z : Fin d → Duo n 1 => fun i => (z i).1) by fun_prop).aemeasurable
    (b.1.comp m).aestronglyMeasurable]
  rfl

theorem added_distance (hb : 0 < β) (hn : 0 < n) (z : Sample n × (Fin d → Duo n 1)) :
    dist (beforePanel β n d z) (barePanel β n d z) ≤ 2 * addedFraction n := by
  have c : 0 ≤ addedFraction n := by unfold addedFraction;positivity
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  change dist (Rblock β (z.2 i.1).1 (z.2 i.2).1)
    (decodeBlock (stitch β (z.2 i.1),stitch β (z.2 i.2))) ≤ _
  rw [add_block hb hn,dist_eq_norm,sub_smul,one_smul]
  set X := Rblock β (z.2 i.1).1 (z.2 i.2).1
  set Y := Rblock β (z.2 i.1).2 (z.2 i.2).2
  rw [show X - (X - addedFraction n • X + addedFraction n • Y) = addedFraction n • (X-Y)
    by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg c,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (cross_unit ..) (cross_unit ..)).trans (by norm_num))) c
end SKDBath

section SKDLimits

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem bare_lipschitz (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (F : PinPanel d →ᵇ ℝ) {L : ℝ≥0} (e : LipschitzWith L F) :
    ‖(∫ A, F A ∂(beforeLaw hg hb n d).toMeasure) - ∫ A, F A ∂(barePanelLaw hg hb n d).toMeasure‖ ≤
      L * (2 * addedFraction n) := by
  have b := before_panel_meas β n d
  have c := bare_panel_meas β n d
  rw [beforeLaw,barePanelLaw,measuredPush,measuredPush,ProbabilityMeasure.coe_mk,
    ProbabilityMeasure.coe_mk,integral_map b.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map c.aemeasurable F.continuous.aestronglyMeasurable,
    ← integral_sub (tame_int (pair_tame (weight_tame F) b)) (tame_int (pair_tame (weight_tame F) c))]
  refine (norm_integral_le_of_norm_le_const (C:=(L:ℝ) * (2 * addedFraction n)) ?_).trans_eq (by simp)
  filter_upwards with z
  rw [← dist_eq_norm]
  exact (e.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (added_distance hb hn z) L.coe_nonneg)

theorem before_limit {Λ : ProbabilityMeasure (PinPanel d)} (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k => barePanelLaw hg hb (M k) d) atTop (𝓝 Λ)) :
    Tendsto (fun k => beforeLaw hg hb (M k) d) atTop (𝓝 Λ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at u ⊢
  intro f q e
  have j := u f q e
  obtain ⟨L,r⟩ := e
  let F : PinPanel d →ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have a : Tendsto (fun k => (L:ℝ) * (2 * addedFraction (M k))) atTop (𝓝 0) := by
    simpa using (((addedFraction_limit.comp t).const_mul (2:ℝ)).const_mul (L:ℝ))
  have b : Tendsto (fun k => (∫ A, f A ∂(beforeLaw hg hb (M k) d).toMeasure) -
      ∫ A, f A ∂(barePanelLaw hg hb (M k) d).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with k h
    exact bare_lipschitz hg hb h F r
  simpa only [sub_add_cancel,zero_add] using b.add j

theorem original_deleted_limits (a : atLastSite hg hb M ν ρ η) :
    ∃ (φ : ℕ → ℕ) (Λ : ∀ d, ProbabilityMeasure (PinPanel d)), StrictMono φ ∧
      ∀ d, Tendsto (fun k => beforeLaw hg hb (M (φ k)) d) atTop (𝓝 (Λ d)) ∧
        ∀ F : PinPanel d →ᵇ ℝ,
          Tendsto (fun k => ∫ J, ∫ z, F (clone_original_full_overlap_panel β z)
            ∂iidPaths (deletedGibbs Γ β J) d ∂disorder (M (φ k))) atTop
              (𝓝 (∫ A, F A ∂(Λ d).toMeasure)) := by
  obtain ⟨φ,Λ,h,q⟩ := common_deleted_subsequence a
  refine ⟨φ,Λ,h,fun d => ?_⟩
  have b := before_limit (a.1.comp h.tendsto_atTop) (q d)
  refine ⟨b,fun F => ?_⟩
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp b F).congr
  exact fun k => before_read hg hb _ (weight_tame F)
end SKDLimits

section SKDFlatten

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {L : ℕ}

def flattenRows (z : Fin L → Fin d → P) (i : Fin (L*d)) :=
  z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem flat_meas (L d : ℕ) : Measurable (flattenRows (L:=L) (d:=d) (P:=P)) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

omit [MeasurableSpace P] in
theorem flat_eval (z : Fin L → Fin d → P) (i : Fin L) (a : Fin d) :
    flattenRows z (finProdFinEquiv (i,a)) = z i a := by simp [flattenRows]

theorem flat_iid (μ : Measure P) [IsProbabilityMeasure μ] (L d : ℕ) :
    (iidPaths (iidPaths μ d) L).map flattenRows = iidPaths μ (L*d) := by
  let e : Fin (L*d) → Fin L × Fin d := finProdFinEquiv.symm
  let f := fun x : Fin L × Fin d → P => fun i => x (e i)
  let c := (MeasurableEquiv.curry (Fin L) (Fin d) P).symm
  have p : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have a := Measure.infinitePi_map_curry_symm (fun (_ : Fin L) (_ : Fin d) => μ)
  have b := @Measure.map_infinitePi_infinitePi_of_inj (Fin L × Fin d) (Fin (L*d))
    (fun _ => P) _ (fun _ => μ) _ e (Equiv.injective _)
  have h := (congrArg (Measure.map f) a).trans b
  rw [Measure.map_map p c.measurable] at h
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

def separateRows (z : Fin L → Fin d → P × T) :=
  (fun i => (flattenRows z i).1,fun i => (flattenRows z i).2)

theorem separate_meas (L d : ℕ) :
    Measurable (separateRows (L:=L) (d:=d) (P:=P) (T:=T)) :=
  (MeasurableEquiv.arrowProdEquivProdArrow P T (Fin (L*d))).measurable.comp (flat_meas L d)

theorem separate_iid (μ : Measure P) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (L d : ℕ) :
    (iidPaths (iidPaths (μ.prod ν) d) L).map separateRows =
      (iidPaths μ (L*d)).prod (iidPaths ν (L*d)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow P T (Fin (L*d))
  change Measure.map (e ∘ flattenRows) _ = _
  rw [← Measure.map_map e.measurable (flat_meas L d),flat_iid]
  exact (measurePreserving_arrowProdEquivProdArrow P T (Fin (L*d)) (fun _ => μ) (fun _ => ν)).map_eq
end SKDFlatten

section SKDAugment

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def attachFraction (μ : ProbabilityMeasure P) (u : ℝ) :=
  measuredPush μ.toMeasure (show Measurable (fun x : P => (u,x)) by fun_prop)

theorem fraction_limit {Λ : ProbabilityMeasure (PinPanel d)} (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k => beforeLaw hg hb (M k) d) atTop (𝓝 Λ)) :
    Tendsto (fun k => attachFraction (beforeLaw hg hb (M k) d) (addedFraction (M k))) atTop
      (𝓝 (attachFraction Λ 0)) := by
  let A := fun k => beforeLaw hg hb (M k) d
  have p : Tendsto (fun k => attachFraction (A k) 0) atTop (𝓝 (attachFraction Λ 0)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous A Λ u
      (show Continuous (fun x => ((0:ℝ),x)) by fun_prop)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at p ⊢
  intro f q e
  have j := p f q e
  obtain ⟨L,r⟩ := e
  let F : ℝ × PinPanel d →ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have W : Tame f := weight_tame F
  have a : Tendsto (fun k => (L:ℝ) * |addedFraction (M k)|) atTop (𝓝 0) := by
    simpa using ((addedFraction_limit.comp t).abs.const_mul (L:ℝ))
  have b : Tendsto (fun k => (∫ z, f z ∂(attachFraction (A k) (addedFraction (M k))).toMeasure) -
      ∫ z, f z ∂(attachFraction (A k) 0).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
    filter_upwards with k
    have H (s : ℝ) : Measurable (fun x : PinPanel d => (s,x)) := by fun_prop
    rw [attachFraction,attachFraction,measuredPush,measuredPush,ProbabilityMeasure.coe_mk,ProbabilityMeasure.coe_mk,
      integral_map (H _).aemeasurable r.continuous.aestronglyMeasurable,
      integral_map (H _).aemeasurable r.continuous.aestronglyMeasurable,
      ← integral_sub (tame_int (pair_tame W (H _))) (tame_int (pair_tame W (H _)))]
    refine (norm_integral_le_of_norm_le_const (C:=(L:ℝ) * |addedFraction (M k)|) ?_).trans_eq (by simp)
    filter_upwards with z
    rw [← dist_eq_norm]
    apply (r.dist_le_mul _ _).trans
    simp [Prod.dist_eq]
  simpa only [sub_add_cancel,zero_add] using b.add j
end SKDAugment

section SKDFeed

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
variable {L : ℕ}

abbrev SpinDraw (L d : ℕ) := Fin (L*d) → History 1
abbrev PanelScale (L d : ℕ) := ℝ × PinPanel (L*d)

def feedData (β : ℝ) (w : Fin m → Fin d) (A : PanelScale L d) (s : SpinDraw L d) : BatchData L d :=
  (A.1,fun j => A.2 (finProdFinEquiv j.1,finProdFinEquiv j.2),
    fun j => Rblock β (s (finProdFinEquiv j.1)) (s (finProdFinEquiv j.2)),
    fun _ => 0,
    fun i => cloneOriginalSiteMoment β w (fun a => s (finProdFinEquiv (i,a))) 0)

def feedResponse (β : ℝ) (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (z : PanelScale L d × SpinDraw L d) :=
  dataResponse β (finiteSiteTest F) (feedData β w z.1 z.2)

theorem feed_meas (β : ℝ) (w : Fin m → Fin d) (L : ℕ) :
    Measurable (fun z : PanelScale L d × SpinDraw L d => feedData β w z.1 z.2) := by
  unfold feedData
  refine measurable_fst.fst.prodMk ((measurable_pi_lambda _ (fun j =>
    (measurable_pi_apply _).comp measurable_fst.snd)).prodMk (Measurable.prodMk ?_
    (measurable_const.prodMk ?_)))
  · exact measurable_pi_lambda _ fun j => (clone_panel_full_meas β _ _).comp measurable_snd
  · exact measurable_pi_lambda _ fun i => (clone_original_site_moment_meas β w (0:Fin 1)).comp
      (f:=fun z : PanelScale L d × SpinDraw L d => fun a => z.2 (finProdFinEquiv (i,a))) (by fun_prop)

theorem feed_tame [NeZero L] (β : ℝ) (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Tame (feedResponse (L:=L) β w F) :=
  ⟨(data_continuous β (finiteSiteTest F)).measurable.comp (feed_meas β w L),1,
   fun _ => gram_reading_cap _⟩

theorem feed_fixed [NeZero L] (β : ℝ) (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (s : SpinDraw L d) : Continuous (fun A => feedResponse β w F (A,s)) := by
  apply (data_continuous β (finiteSiteTest F)).comp
    (f:=fun A : PanelScale L d => feedData β w A s)
  unfold feedData
  exact continuous_fst.prodMk ((continuous_pi (fun j => (continuous_apply _).comp continuous_snd)).prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_const)))

theorem feed_exact (β : ℝ) (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (z : BathDraw n d L) :
    dataResponse β (finiteSiteTest F) (panelData β w z) =
      feedResponse β w F ((addedFraction n,clone_original_full_overlap_panel β (separateRows z).1),
        (separateRows z).2) := by
  have e (x : MarkedPanel d) : finiteSiteTest F x = F x.1 * x.2.1.val := rfl
  unfold feedResponse dataResponse
  simp only [e,dataPanel,panelData,feedData,separateRows,clone_original_full_overlap_panel,flat_eval]
  congr 2
  funext p
  simp only [dataGram,flattenRows,Equiv.symm_apply_apply]
end SKDFeed

section SKDFeedAvg

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
variable {L : ℕ}

def feedAverage (Γ β : ℝ) (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (A : PanelScale L d) :=
  ∫ s, feedResponse β w F (A,s) ∂iidPaths (freeLoops 1 Γ β) (L*d)

theorem feed_integral_cont [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (w : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) : Continuous (feedAverage (L:=L) Γ β w F) := by
  have := free_prob hg hb 1
  apply continuous_of_dominated (F:=fun (A : PanelScale L d) s => feedResponse β w F (A,s))
    (bound:=fun _ => 1)
  · intro A
    exact ((feed_tame β w F).1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro A
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact gram_reading_cap _
  · exact integrable_const _
  exact .of_forall (feed_fixed β w F)

theorem feed_integral_tame [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (w : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) : Tame (feedAverage (L:=L) Γ β w F) := by
  have := free_prob hg hb 1
  exact tame_avg (feed_tame β w F) _

theorem freeze_bath [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (w : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) :
    (∫ z, dataResponse β (finiteSiteTest F) (panelData β w z) ∂iidPaths (bathSample Γ β J d) L) =
      ∫ p, feedAverage (L:=L) Γ β w F (addedFraction n,clone_original_full_overlap_panel β p)
        ∂iidPaths (deletedGibbs Γ β J) (L*d) := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have : IsProbabilityMeasure (deletedGibbs Γ β J) := reweight_prob _ (bath_action_tame β J)
  let G (z : (Fin (L*d) → History n) × SpinDraw L d) :=
    ((addedFraction n,clone_original_full_overlap_panel β z.1),z.2)
  have g : Measurable G :=
    (measurable_const.prodMk ((show Measurable
      (clone_original_full_overlap_panel (n:=n) (R:=Fin (L*d)) β) from
      measurable_pi_lambda _ fun _ => clone_panel_full_meas ..).comp measurable_fst)).prodMk measurable_snd
  have t : Tame (fun z => feedResponse β w F (G z)) := pair_tame (feed_tame β w F) g
  have k := separate_iid (deletedGibbs Γ β J) (freeLoops 1 Γ β) L d
  simp_rw [feed_exact β w F]
  rw [← integral_map (φ:=separateRows) (f:=fun z => feedResponse β w F (G z))
    (separate_meas L d).aemeasurable t.1.aestronglyMeasurable]
  unfold bathSample unweightedPair
  rw [k,integral_prod _ (tame_int t)]
  rfl
end SKDFeedAvg

section SKDDataExact

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {L : ℕ}

theorem exact_batch_test [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (n : ℕ) :
    (∫ z, dataResponse β (finiteSiteTest F) z ∂(physicalDataLaw hg hb w L n).toMeasure) =
    ∫ A, feedAverage (L:=L) Γ β w F A
      ∂(attachFraction (beforeLaw hg hb n (L*d)) (addedFraction n)).toMeasure := by
  have h := data_on_pairs β w n L
  have j : Tame (dataResponse (l:=L) β (finiteSiteTest F)) :=
    ⟨(data_continuous β (finiteSiteTest F)).measurable,1,fun _ => gram_reading_cap _⟩
  have e := feed_integral_tame (L:=L) hg hb w F
  have a : Measurable (fun x : PinPanel (L*d) => (addedFraction n,x)) :=
    measurable_const.prodMk measurable_id
  rw [physicalDataLaw,measuredPush,ProbabilityMeasure.coe_mk,integral_map h.aemeasurable j.1.aestronglyMeasurable,
    Measure.integral_compProd (tame_int (pair_tame j h)),attachFraction,measuredPush,
    ProbabilityMeasure.coe_mk,integral_map a.aemeasurable e.1.aestronglyMeasurable,
    before_read hg hb n (pair_tame e a)]
  apply integral_congr_ae
  filter_upwards with J
  exact freeze_bath hg hb J w F

def batchValue (Γ β : ℝ) (Λ : ∀ d, ProbabilityMeasure (PinPanel d)) (w : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) (L : ℕ) :=
  ∫ A, feedAverage (L:=L) Γ β w F (0,A) ∂(Λ (L*d)).toMeasure

theorem actual_fixed_batch [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    {Λ : ∀ d, ProbabilityMeasure (PinPanel d)} (w : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k => beforeLaw hg hb (M k) (L*d)) atTop (𝓝 (Λ (L*d)))) :
    Tendsto (fun k => ∫ z, dataResponse β (finiteSiteTest F) z
      ∂(physicalDataLaw hg hb w L (M k)).toMeasure) atTop (𝓝 (batchValue Γ β Λ w F L)) := by
  have b := feed_integral_tame (L:=L) hg hb w F
  obtain ⟨m,C,r⟩ := b
  let G := BoundedContinuousFunction.ofNormedAddCommGroup _ (feed_integral_cont (L:=L) hg hb w F)
    C (fun x => (Real.norm_eq_abs _).trans_le (r x))
  have s := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (fraction_limit t u) G
  have e : (∫ z, G z ∂(attachFraction (Λ (L*d)) 0).toMeasure) = batchValue Γ β Λ w F L := by
    rw [attachFraction,measuredPush,ProbabilityMeasure.coe_mk,integral_map
      (show Measurable (fun x : PinPanel (L*d) => ((0:ℝ),x)) by fun_prop).aemeasurable
      G.continuous.aestronglyMeasurable]
    rfl
  rw [e] at s
  exact s.congr fun k => (exact_batch_test hg hb w F _).symm
end SKDDataExact

-- REPORTS
end SK
end
end
#check SK.bare_compact
#print axioms SK.bare_compact
#check SK.common_deleted_subsequence
#print axioms SK.common_deleted_subsequence
#check SK.before_panel_meas
#print axioms SK.before_panel_meas
#check SK.project_bath
#print axioms SK.project_bath
#check SK.before_read
#print axioms SK.before_read
#check SK.added_distance
#print axioms SK.added_distance
#check SK.bare_lipschitz
#print axioms SK.bare_lipschitz
#check SK.before_limit
#print axioms SK.before_limit
#check SK.original_deleted_limits
#print axioms SK.original_deleted_limits
#check SK.flat_meas
#print axioms SK.flat_meas
#check SK.flat_eval
#print axioms SK.flat_eval
#check SK.flat_iid
#print axioms SK.flat_iid
#check SK.separate_meas
#print axioms SK.separate_meas
#check SK.separate_iid
#print axioms SK.separate_iid
#check SK.fraction_limit
#print axioms SK.fraction_limit
#check SK.feed_meas
#print axioms SK.feed_meas
#check SK.feed_tame
#print axioms SK.feed_tame
#check SK.feed_fixed
#print axioms SK.feed_fixed
#check SK.feed_exact
#print axioms SK.feed_exact
#check SK.feed_integral_cont
#print axioms SK.feed_integral_cont
#check SK.feed_integral_tame
#print axioms SK.feed_integral_tame
#check SK.freeze_bath
#print axioms SK.freeze_bath
#check SK.exact_batch_test
#print axioms SK.exact_batch_test
#check SK.actual_fixed_batch
#print axioms SK.actual_fixed_batch
