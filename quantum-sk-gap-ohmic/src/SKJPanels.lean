module
public import SKDCheckpoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKJProject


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

variable {φ : ℕ → ℕ} {Λ : JointPanels}

def restrictPanel (r : Fin d ↪ Fin m) (B : PinPanel m) : PinPanel d :=
  fun p => B (r p.1,r p.2)

theorem restrict_cont (r : Fin d ↪ Fin m) : Continuous (restrictPanel r) :=
  continuous_pi fun _ => continuous_apply _

theorem restrict_samples (μ : Measure P) [IsProbabilityMeasure μ] (r : Fin d ↪ Fin m) :
    (iidPaths μ m).map (fun x i => x (r i)) = iidPaths μ d := by
  unfold iidPaths
  rw [← Measure.infinitePi_eq_pi,← Measure.infinitePi_eq_pi]
  exact @Measure.map_infinitePi_infinitePi_of_inj (Fin m) (Fin d) (fun _ => P) _
    (fun _ => μ) _ _ r.injective

theorem restrict_before (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (r : Fin d ↪ Fin m) :
    (beforeLaw hg hb n m).toMeasure.map (restrictPanel r) = (beforeLaw hg hb n d).toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have f := weight_tame F
  have e := (restrict_cont r).measurable
  rw [integral_map e.aemeasurable F.continuous.aestronglyMeasurable,
    before_read hg hb n (pair_tame f e),before_read hg hb n f]
  apply integral_congr_ae
  filter_upwards with J
  have := free_prob hg hb n
  have : IsProbabilityMeasure (deletedGibbs Γ β J) := reweight_prob _ (bath_action_tame β J)
  have h : Measurable (clone_original_full_overlap_panel (n:=n) (R:=Fin d) β) :=
    measurable_pi_lambda _ fun _ => clone_panel_full_meas ..
  rw [← restrict_samples (deletedGibbs Γ β J) r,integral_map
    (f:=fun p => F (clone_original_full_overlap_panel β p))
    (show Measurable (fun x : Fin m → History n => fun i => x (r i)) by fun_prop).aemeasurable
    (f.1.comp h).aestronglyMeasurable]
  rfl

theorem joint_project (p : deletedConvergence hg hb M φ Λ) (r : Fin d ↪ Fin m) :
    (Λ m).toMeasure.map (restrictPanel r) = (Λ d).toMeasure := by
  have a := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (p.2 m) (restrict_cont r)
  have e (n : ℕ) : (beforeLaw hg hb n m).map (restrict_cont r).measurable.aemeasurable =
      beforeLaw hg hb n d := Subtype.ext (restrict_before hg hb n r)
  simp_rw [e] at a
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique a (p.2 d))

theorem bare_same_limit (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ) (d : ℕ) :
    Tendsto (fun k => barePanelLaw hg hb (M (φ k)) d) atTop (𝓝 (Λ d)) := by
  have t : Tendsto (fun k => M (φ k)) atTop atTop := a.1.comp p.1.tendsto_atTop
  have u := p.2 d
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at u ⊢
  intro f q e
  have j := u f q e
  obtain ⟨L,r⟩ := e
  let F : PinPanel d →ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have b : Tendsto (fun k => (L:ℝ) * (2 * addedFraction (M (φ k)))) atTop (𝓝 0) := by
    simpa using (((addedFraction_limit.comp t).const_mul (2:ℝ)).const_mul (L:ℝ))
  have z : Tendsto (fun k => (∫ A, f A ∂(beforeLaw hg hb (M (φ k)) d).toMeasure) -
      ∫ A, f A ∂(barePanelLaw hg hb (M (φ k)) d).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with k h
    exact bare_lipschitz hg hb h F r
  simpa only [sub_sub_cancel,sub_zero] using j.sub z

theorem deleted_on_support (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    {B : PinPanel d} (w : B ∈ (Λ d).toMeasure.support) :
    B ∈ (ρ.toMeasure.map (markedProjection d)).support := by
  rw [Measure.mem_support_iff_forall]
  intro U e
  obtain ⟨V,i,o,j⟩ := exists_mem_nhds_isClosed_subset e
  obtain ⟨W,k,g,l⟩ := mem_nhds_iff.mp i
  have q := (Measure.mem_support_iff_forall B).mp w W (g.mem_nhds l)
  have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (bare_same_limit a p d) g
  obtain ⟨c,c₀,c₁⟩ := exists_between q
  have c₂ : c ≠ ⊤ := (c₁.trans_le le_top).ne
  apply lt_of_lt_of_le _ (measure_mono j)
  rw [Measure.map_apply (marked_proj_cont d).measurable o.measurableSet]
  by_contra! y
  have z := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (a.2.1.1.2.comp p.1.tendsto_atTop) (o.preimage (marked_proj_cont d))).trans y
  have v : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-rowBudget d β)*c.toReal) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (ENNReal.toReal_pos c₀.ne' c₂))
  obtain ⟨n,h,r,s⟩ := (((a.1.comp p.1.tendsto_atTop).eventually (eventually_gt_atTop 0)).and
    ((eventually_lt_of_lt_liminf (c₁.trans_le t)).and (eventually_lt_of_limsup_lt (z.trans_lt v)))).exists
  have b : c < (barePanelLaw hg hb (M (φ n)) d).toMeasure V := r.trans_le (measure_mono k)
  exact (not_lt_of_ge (bare_event_compare hg hb h o.measurableSet).1)
    ((ENNReal.toReal_lt_of_lt_ofReal s).trans (mul_lt_mul_of_pos_left
      ((ENNReal.toReal_lt_toReal c₂ (measure_ne_top _ _)).mpr b) (Real.exp_pos _)))
end SKJProject

section SKJArray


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

variable {φ : ℕ → ℕ} {Λ : JointPanels}

def paddedJoint (Λ : JointPanels) (n : ℕ) : ProbabilityMeasure FullBlocks :=
  (Λ n).map (pad_continuous n).measurable.aemeasurable

def realizesPanels (τ : ProbabilityMeasure FullBlocks) (Λ : JointPanels) :=
  ∀ {d : ℕ} (r : Fin d ↪ ℕ), τ.toMeasure.map (panelRead r) = (Λ d).toMeasure

theorem pad_stabilizes (p : deletedConvergence hg hb M φ Λ) (r : Fin d ↪ ℕ) :
    ∀ᶠ k in atTop, (paddedJoint Λ k).map (panel_continuous r).measurable.aemeasurable = Λ d := by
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
  exact joint_project p f

theorem pad_coord_tight (p : deletedConvergence hg hb M φ Λ) (a : ℕ × ℕ) :
    IsTightMeasureSet (Set.range (fun n => (paddedJoint Λ n).toMeasure.map (fun x => x a))) := by
  let d := a.1+a.2+1
  let i : Fin d × Fin d := (⟨a.1,by unfold d;omega⟩,⟨a.2,by unfold d;omega⟩)
  let f := fun n => (paddedJoint Λ n).map (measurable_pi_apply a).aemeasurable
  have t : Tendsto f atTop (𝓝 ((Λ d).map (measurable_pi_apply i).aemeasurable)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [pad_stabilizes p (initialPins d)] with n e
    rw [← e]
    apply Subtype.ext
    change ((paddedJoint Λ n).toMeasure.map (panelRead _)).map (fun B => B i) = _
    rw [Measure.map_map (measurable_pi_apply i) (panel_continuous _).measurable]
    rfl
  apply (isTightMeasureSet_of_isCompact_closure t.isCompact_insert_range.closure).subset
  rintro _ ⟨k,rfl⟩
  exact ⟨f k,Set.mem_insert_of_mem _ (Set.mem_range_self k),rfl⟩

theorem pad_compact (p : deletedConvergence hg hb M φ Λ) :
    IsCompact (closure (Set.range (paddedJoint Λ))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε h
  obtain ⟨u,v,w⟩ := ENNReal.exists_pos_sum_of_countable h.ne' (ℕ × ℕ)
  choose K c b using fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (pad_coord_tight p i) (u i) (by exact_mod_cast v i)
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

theorem deleted_array (p : deletedConvergence hg hb M φ Λ) :
    ∃ τ : ProbabilityMeasure FullBlocks, realizesPanels τ Λ := by
  obtain ⟨τ,_,ψ,t,v⟩ := (pad_compact p).tendsto_subseq (x:=paddedJoint Λ)
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨τ,fun {d} r => ?_⟩
  have q := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ v (panel_continuous r)
  have e := t.tendsto_atTop.eventually (pad_stabilizes p r)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique q (tendsto_const_nhds.congr' (e.mono fun _ b => b.symm)))

theorem array_preserving {τ : ProbabilityMeasure FullBlocks} (u : realizesPanels τ Λ) (r : ℕ ↪ ℕ) :
    MeasurePreserving (shiftBlocks r) τ.toMeasure τ.toMeasure := by
  refine ⟨(shift_blocks_cont r).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  rw [← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      ← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      Measure.map_map (panel_continuous _).measurable (shift_blocks_cont r).measurable]
  exact congrArg (fun q => ∫ A, panelWeight F n A ∂q)
    ((u (initialPins n)).trans (u ((initialPins n).trans r)).symm)
end SKJArray

section SKJPositive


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

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {τ : ProbabilityMeasure FullBlocks} {A : FullBlocks}

theorem j_support (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (r : Fin d ↪ ℕ) :
    panelRead r A ∈ (ρ.toMeasure.map (markedProjection d)).support := by
  apply deleted_on_support a p
  rw [← u r,Measure.mem_support_iff_forall]
  intro U h
  obtain ⟨V,i,o,j⟩ := mem_nhds_iff.mp h
  refine lt_of_lt_of_le ?_ (measure_mono i)
  rw [Measure.map_apply (panel_continuous _).measurable o.measurableSet]
  exact (Measure.mem_support_iff_forall A).mp z _ ((panel_continuous r).continuousAt (o.mem_nhds j))

theorem j_closed (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (r : Fin d ↪ ℕ)
    {C : Set (PinPanel d)} (o : IsClosed C)
    (f : ∀ k (y : Fin d → History (M k + 1)), clone_original_full_overlap_panel β y ∈ C) :
    panelRead r A ∈ C := by
  apply Measure.support_subset_of_isClosed o _ (j_support a p u z r)
  change ∀ᵐ B ∂(ρ.toMeasure.map (markedProjection d)), B ∈ C
  apply (ae_map_iff (marked_proj_cont d).measurable.aemeasurable o.measurableSet).mpr
  filter_upwards [Measure.support_mem_ae] with x g
  have e := empirical_point a.2.1.1 (initialPins d) (Fin.elim0 : Fin 0 → Fin d) g
  exact fiber_closed_rule a.2.1.1 e (o.preimage (continuous_fst (Y:=↥Band))) f

theorem j_static (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) {i j : ℕ} (h : i ≠ j) :
    A (i,j) = cloneStaticProjection hb (A (i,j)) := by
  let r : Fin 2 ↪ ℕ := ⟨![i,j],by
    intro b c
    fin_cases b <;> fin_cases c <;> simp [h,h.symm]⟩
  have o : IsClosed {B : PinPanel 2 | B (0,1) = cloneStaticProjection hb (B (0,1))} :=
    isClosed_eq (continuous_apply _) ((clone_static_projection_cont hb).comp (continuous_apply _))
  apply Measure.support_subset_of_isClosed o _ (j_support a p u z r)
  apply (ae_map_iff (marked_proj_cont 2).measurable.aemeasurable o.measurableSet).mpr
  filter_upwards [retained_good a.2.1.1] with x g
  exact g.2.1 _ _ ((initialPins 2).injective.ne (by decide : (0 : Fin 2) ≠ 1))

abbrev JMat := ℕ → ℕ → ℝ
def jCoord (hb : 0 < β) (A : FullBlocks) : JMat :=
  fun i j => inner ℝ (probeMark hb 0) (A (i,j))
def JPos (K : JMat) :=
  (∀ i j, K i j = K j i) ∧
  ∀ (n : ℕ) (r : Fin n → ℕ) (b : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, b i * b j * K (r i) (r j)

theorem j_square (hb : 0 < β) (x : Fin d → History n) (b : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*inner ℝ (probeMark hb 0) (Rblock β (x i) (x j)) := by
  simp only [static_project hb,static_formula,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  apply div_nonneg _ (Nat.cast_nonneg _)
  simp_rw [show ∀ i, (∑ j, ∑ k, b i*b j*(timeMean β k (x i)*timeMean β k (x j))) =
    ∑ k, ∑ j, b i*b j*(timeMean β k (x i)*timeMean β k (x j)) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  convert sq_nonneg (∑ i, b i*timeMean β k (x i)) using 1
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem j_history (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (r : Fin d → ℕ)
    {C : Set (PinPanel d)} (o : IsClosed C)
    (f : ∀ k (y : Fin d → History (M k + 1)), clone_original_full_overlap_panel β y ∈ C) :
    (fun t : Fin d × Fin d => A (r t.1,r t.2)) ∈ C := by
  let N := Finset.univ.sup r + 1
  let v : Fin d → Fin N := fun j => ⟨r j, Nat.lt_succ_of_le (Finset.le_sup (f:=r) (mem_univ j))⟩
  let U : PinPanel N → PinPanel d := fun B t => B (v t.1,v t.2)
  have c : Continuous U := continuous_pi fun _ => continuous_apply _
  exact j_closed a p u z (initialPins N) (o.preimage c) (fun k y => f k (y ∘ v))

theorem j_positive (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) :
    JPos (jCoord hb A) ∧ ∀ i, jCoord hb A i i ≤ 1 := by
  refine ⟨⟨fun i j => ?_,fun n r b => ?_⟩,fun i => ?_⟩
  · have o : IsClosed {B : PinPanel 2 | inner ℝ (probeMark hb 0) (B (0,1)) =
        inner ℝ (probeMark hb 0) (B (1,0))} := isClosed_eq (by fun_prop) (by fun_prop)
    apply j_history a p u z ![i,j] o
    intro k y
    change inner ℝ _ (Rblock β (y 0) (y 1)) = inner ℝ _ (Rblock β (y 1) (y 0))
    simp only [static_project hb,static_formula]
    simp [mul_comm]
  · have o : IsClosed {B : PinPanel n | 0 ≤ ∑ i, ∑ j, b i*b j*inner ℝ (probeMark hb 0) (B (i,j))} :=
      isClosed_le continuous_const (by fun_prop)
    exact j_history a p u z r o (fun _ y => j_square hb y b)
  · have o : IsClosed {B : PinPanel 1 | ‖B (0,0)‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have h : ‖A (i,i)‖ ≤ 1 := j_history a p u z (fun _ => i) o (fun _ y => cross_unit β (y 0) (y 0))
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_one₀ (probe_cap hb 0) (norm_nonneg _) h)

def jPair (D E B : Kern) :=
  ‖D‖ ≤ 1 ∧ (∀ v w, inner ℝ (clockRank v w) D = inner ℝ (clockRank w v) D) ∧
  ∀ v, 2*|inner ℝ (clockRank v v) B| ≤ inner ℝ (clockRank v v) D + inner ℝ (clockRank v v) E

theorem j_pair_closed : IsClosed {t : Kern × Kern × Kern | jPair t.1 t.2.1 t.2.2} := by
  unfold jPair
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter
    (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun v => isClosed_le (by fun_prop) (by fun_prop)))

theorem j_pair (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (z : A ∈ τ.toMeasure.support) (i j : ℕ) :
    jPair (A (i,i)) (A (j,j)) (A (i,j)) := by
  let v : PinPanel 2 → Kern × Kern × Kern := fun B => (B (0,0),B (1,1),B (0,1))
  have h : Continuous v := by unfold v; fun_prop
  exact j_history a p u z ![i,j] (j_pair_closed.preimage h) fun _ y =>
    ⟨cross_unit β (y 0) (y 0),(positive_diagonal β (y 0)).1,rank_gram β (y 0) (y 1)⟩
end SKJPositive

-- REPORTS
end SK
end
end
#check SK.restrict_cont
#print axioms SK.restrict_cont
#check SK.restrict_samples
#print axioms SK.restrict_samples
#check SK.restrict_before
#print axioms SK.restrict_before
#check SK.joint_project
#print axioms SK.joint_project
#check SK.bare_same_limit
#print axioms SK.bare_same_limit
#check SK.deleted_on_support
#print axioms SK.deleted_on_support
#check SK.pad_stabilizes
#print axioms SK.pad_stabilizes
#check SK.pad_coord_tight
#print axioms SK.pad_coord_tight
#check SK.pad_compact
#print axioms SK.pad_compact
#check SK.deleted_array
#print axioms SK.deleted_array
#check SK.array_preserving
#print axioms SK.array_preserving
#check SK.j_support
#print axioms SK.j_support
#check SK.j_closed
#print axioms SK.j_closed
#check SK.j_static
#print axioms SK.j_static
#check SK.j_square
#print axioms SK.j_square
#check SK.j_history
#print axioms SK.j_history
#check SK.j_positive
#print axioms SK.j_positive
#check SK.j_pair_closed
#print axioms SK.j_pair_closed
#check SK.j_pair
#print axioms SK.j_pair
