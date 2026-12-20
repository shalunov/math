module

public import SKR102ActualMarkedFinitePanel

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d m L : ℕ}

def r102MarkedDeletedDrawKernel (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    Kernel (Sample n) (Fin d→History n) :=
  ⟨fun J=>iidPaths (clonePrimalMarkedDeleted Γ β K J) d, by
    exact sequence_meas (r102_marked_deleted_meas hg hb K n)
      (r102_marked_deleted_probability hg hb K (n:=n)) d⟩

instance r102_marked_deleted_draw_markov (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    IsMarkovKernel (r102MarkedDeletedDrawKernel hg hb K n d) := by
  constructor
  intro J
  have := r102_marked_deleted_probability hg hb K J
  change IsProbabilityMeasure (iidPaths (clonePrimalMarkedDeleted Γ β K J) d)
  infer_instance

def r102MarkedBeforePanelLaw (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    ProbabilityMeasure (PinPanel d) :=
  measuredPush ((disorder n) ⊗ₘ r102MarkedDeletedDrawKernel hg hb K n d)
    (show Measurable (fun z : Sample n × (Fin d→History n)=>clone_original_full_overlap_panel β z.2)
      from (Measurable.of_eval fun _=>clone_panel_full_meas ..).comp measurable_snd)

theorem r102_marked_before_read (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n : ℕ)
    {F : PinPanel d→ℝ} (hF : Tame F) :
    (∫ A,F A ∂(r102MarkedBeforePanelLaw hg hb K n d).toMeasure) =
      ∫ J : Sample n,∫ p,F (clone_original_full_overlap_panel β p)
        ∂iidPaths (clonePrimalMarkedDeleted Γ β K J) d ∂disorder n := by
  have h : Measurable (fun z : Sample n × (Fin d→History n)=>clone_original_full_overlap_panel β z.2) :=
    (Measurable.of_eval fun _=>clone_panel_full_meas ..).comp measurable_snd
  rw [r102MarkedBeforePanelLaw,measuredPush,ProbabilityMeasure.coe_mk,
    integral_map h.aemeasurable hF.1.aestronglyMeasurable,
    Measure.integral_compProd (tame_int (pair_tame hF h))]
  rfl

/-- Exact finite integration of the actual Gaussian read on the
marked data law by the true fixed marked ring and the literal
original deleted overlap panel. -/
theorem r102_marked_exact_batch_test [NeZero L] (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) (n : ℕ) :
    (∫ z,dataResponse β (finiteSiteTest F) z ∂(r102MarkedPhysicalDataLaw hg hb K w L n).toMeasure) =
      ∫ A,r102MarkedFeedAverage (L:=L) Γ β K w F A
        ∂(attachFraction (r102MarkedBeforePanelLaw hg hb K n (L*d)) (addedFraction n)).toMeasure := by
  have h := data_on_pairs β w n L
  have j : Tame (dataResponse (l:=L) β (finiteSiteTest F)) :=
    ⟨(data_continuous β (finiteSiteTest F)).measurable,1,fun _=>gram_reading_cap _⟩
  have e := r102_marked_feed_tame (L:=L) hg hb K w F
  have a : Measurable (fun x : PinPanel (L*d)=>(addedFraction n,x)) :=
    measurable_const.prodMk measurable_id
  rw [r102MarkedPhysicalDataLaw,measuredPush,ProbabilityMeasure.coe_mk,
    integral_map h.aemeasurable j.1.aestronglyMeasurable,
    Measure.integral_compProd (tame_int (pair_tame j h)),attachFraction,measuredPush,
    ProbabilityMeasure.coe_mk,integral_map a.aemeasurable e.1.aestronglyMeasurable,
    r102_marked_before_read hg hb K n (pair_tame e a)]
  apply integral_congr_ae
  filter_upwards with J
  exact r102_freeze_marked_bath hg hb K J w F

theorem r102_marked_panel_fraction_limit {M : ℕ→ℕ}
    {ν : ℕ→ProbabilityMeasure (PinPanel d)} {Λ : ProbabilityMeasure (PinPanel d)}
    (t : Tendsto M atTop atTop) (u : Tendsto ν atTop (𝓝 Λ)) :
    Tendsto (fun k=>attachFraction (ν k) (addedFraction (M k))) atTop
      (𝓝 (attachFraction Λ 0)) := by
  have p : Tendsto (fun k=>attachFraction (ν k) 0) atTop (𝓝 (attachFraction Λ 0)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν Λ u
      (show Continuous (fun x=>((0:ℝ),x)) by fun_prop)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at p ⊢
  intro f q e
  have j := p f q e
  obtain ⟨C,r⟩ := e
  let F : ℝ×PinPanel d→ᵇ ℝ := {toFun:=f,continuous_toFun:=r.continuous,map_bounded':=q}
  have W : Tame f := weight_tame F
  have a : Tendsto (fun k=>(C:ℝ)*|addedFraction (M k)|) atTop (𝓝 0) := by
    simpa using ((addedFraction_limit.comp t).abs.const_mul (C:ℝ))
  have b : Tendsto (fun k=>(∫ z,f z ∂(attachFraction (ν k) (addedFraction (M k))).toMeasure) -
      ∫ z,f z ∂(attachFraction (ν k) 0).toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ a
    filter_upwards with k
    have H (s : ℝ) : Measurable (fun x : PinPanel d=>(s,x)) := by fun_prop
    rw [attachFraction,attachFraction,measuredPush,measuredPush,
      ProbabilityMeasure.coe_mk,ProbabilityMeasure.coe_mk,
      integral_map (H _).aemeasurable r.continuous.aestronglyMeasurable,
      integral_map (H _).aemeasurable r.continuous.aestronglyMeasurable,
      ←integral_sub (tame_int (pair_tame W (H _))) (tame_int (pair_tame W (H _)))]
    refine (norm_integral_le_of_norm_le_const (C:=(C:ℝ)*|addedFraction (M k)|) ?_).trans_eq (by simp)
    filter_upwards with z
    rw [←dist_eq_norm]
    apply (r.dist_le_mul _ _).trans
    simp [Prod.dist_eq]
  simpa only [sub_add_cancel,zero_add] using b.add j

def r102MarkedBatchValue (Γ β : ℝ) (K : Kern) (Λ : JointPanels)
    (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) (L : ℕ) :=
  ∫ A,r102MarkedFeedAverage (L:=L) Γ β K w F (0,A) ∂(Λ (L*d)).toMeasure

/-- First n→∞ at a fixed genuine draw size L. Only the exact weak limit
of the same marked deleted panel is required, not any substitute law. -/
theorem r102_marked_actual_fixed_batch [NeZero L] (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {Λ : JointPanels} (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ)
    (t : Tendsto M atTop atTop)
    (u : Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) (L*d)) atTop (𝓝 (Λ (L*d)))) :
    Tendsto (fun k=>∫ z,dataResponse β (finiteSiteTest F) z
      ∂(r102MarkedPhysicalDataLaw hg hb K w L (M k)).toMeasure) atTop
      (𝓝 (r102MarkedBatchValue Γ β K Λ w F L)) := by
  obtain ⟨_,C,r⟩ := r102_marked_feed_tame (L:=L) hg hb K w F
  let G := BoundedContinuousFunction.ofNormedAddCommGroup _ (r102_marked_feed_cont (L:=L) hg hb K w F)
    C (fun x=>(Real.norm_eq_abs _).trans_le (r x))
  have s := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (r102_marked_panel_fraction_limit t u) G
  have e : (∫ z,G z ∂(attachFraction (Λ (L*d)) 0).toMeasure) =
      r102MarkedBatchValue Γ β K Λ w F L := by
    rw [attachFraction,measuredPush,ProbabilityMeasure.coe_mk,integral_map
      (show Measurable (fun x : PinPanel (L*d)=>((0:ℝ),x)) by fun_prop).aemeasurable
      G.continuous.aestronglyMeasurable]
    rfl
  rw [e] at s
  exact s.congr fun k=>(r102_marked_exact_batch_test hg hb K w F (M k)).symm

#print axioms SK.r102_marked_before_read
#print axioms SK.r102_marked_exact_batch_test
#print axioms SK.r102_marked_actual_fixed_batch
end SK
