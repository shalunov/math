module

public import SKR102ActualMarkedBathSample

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d m L : ℕ}

/-- Measurable genuine fixed-K deleted bath at the original disorder J. -/
theorem r102_marked_deleted_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n : ℕ) :
    Measurable (clonePrimalMarkedDeleted (n:=n) Γ β K) := by
  have := free_prob hg hb n
  have m : Measurable (fun x : Sample n×History n=>
      Real.exp (bathAction β x.1 x.2 + localMark β K x.2)) :=
    (((G_joint β n).const_mul (cavityAmp n)).add
      ((local_tilt_tame β K n).1.comp measurable_snd)).exp
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [clonePrimalMarkedDeleted,reweight,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS]
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=freeLoops n Γ β)).measurable.inv.ennreal_ofReal.mul
    m.ennreal_ofReal.lintegral_prod_right'

theorem r102_marked_before_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n : ℕ) :
    Measurable (r102MarkedBeforePair (n:=n) Γ β K) := by
  have := r102_marked_ring_probability hg hb K
  let κ : Kernel (Sample n) (History n) := ⟨clonePrimalMarkedDeleted Γ β K,r102_marked_deleted_meas hg hb K n⟩
  have : IsMarkovKernel κ := ⟨fun J=>r102_marked_deleted_probability hg hb K J⟩
  have h := (κ.prod (Kernel.const (Sample n) (ringLaw Γ β K))).measurable
  convert h using 1
  funext J
  rw [Kernel.prod_apply,Kernel.const_apply]
  rfl

def r102MarkedSampledBathKernel (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d L : ℕ) :
    Kernel (Sample n) (BathDraw n d L) :=
  ⟨fun J=>iidPaths (r102MarkedBathSample Γ β K J d) L,by
    have := r102_marked_before_probability hg hb K (n:=n)
    exact sequence_meas (sequence_meas (r102_marked_before_meas hg hb K n) this d)
      (fun _=>inferInstance) L⟩

instance r102_marked_sampled_markov (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d L : ℕ) :
    IsMarkovKernel (r102MarkedSampledBathKernel hg hb K n d L) := by
  constructor
  intro J
  have := r102_marked_before_probability hg hb K J
  change IsProbabilityMeasure (iidPaths (r102MarkedBathSample Γ β K J d) L)
  infer_instance

def r102MarkedPhysicalDataLaw (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (w : Fin m→Fin d) (L n : ℕ) : ProbabilityMeasure (BatchData L d) :=
  measuredPush ((disorder n) ⊗ₘ r102MarkedSampledBathKernel hg hb K n d L) (data_on_pairs β w n L)

/-- At positive L, the true marked random panel reads exactly the
fresh-row weighted original sample. Pointwise old Gram identity is
independent of the chosen same-K path law. -/
theorem r102_marked_data_law_identity [NeZero L] (hg : 0≤Γ) (hb : 0<β)
    (hn : 0<n) (K : Kern) (w : Fin m→Fin d)
    (F : MarkedPanel d→ᵇ ℝ) (hF : ∀ x,|F x|≤1) :
    (∫ z,dataResponse β F z ∂(r102MarkedPhysicalDataLaw hg hb K w L n).toMeasure) =
      ∫ J : Sample n,
        ∫ z,∫ g,physicalBatch β g (F ∘ decodeMarked (lastSpin n) w) z ∂white (Fin n)
          ∂iidPaths (r102MarkedBathSample Γ β K J d) L ∂disorder n := by
  have h := data_on_pairs β w n L
  have j : Tame (dataResponse (l:=L) β F) :=
    ⟨(data_continuous β F).measurable,1,fun z=>gram_reading_cap (dataGram β z,fun i=>F (dataPanel z i))⟩
  rw [r102MarkedPhysicalDataLaw,measuredPush,ProbabilityMeasure.coe_mk,
    integral_map h.aemeasurable j.1.aestronglyMeasurable,
    Measure.integral_compProd (tame_int (pair_tame j h))]
  simp only [data_response_exact hb hn w _ F hF]
  rfl

def r102MarkedFeedAverage (Γ β : ℝ) (K : Kern) (w : Fin m→Fin d)
    (F : PinPanel d→ᵇ ℝ) (A : PanelScale L d) :=
  ∫ s,feedResponse β w F (A,s) ∂iidPaths (ringLaw Γ β K) (L*d)

theorem r102_marked_feed_cont [NeZero L] (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    Continuous (r102MarkedFeedAverage (L:=L) Γ β K w F) := by
  have := r102_marked_ring_probability hg hb K
  apply continuous_of_dominated (F:=fun (A : PanelScale L d) s=>feedResponse β w F (A,s))
    (bound:=fun _=>1)
  · intro A
    exact ((feed_tame β w F).1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro A
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact gram_reading_cap _
  · exact integrable_const _
  exact .of_forall (feed_fixed β w F)

theorem r102_marked_feed_tame [NeZero L] (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    Tame (r102MarkedFeedAverage (L:=L) Γ β K w F) := by
  have := r102_marked_ring_probability hg hb K
  exact tame_avg (feed_tame β w F) _

theorem r102_freeze_marked_bath [NeZero L] (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (J : Sample n) (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    (∫ z,dataResponse β (finiteSiteTest F) (panelData β w z)
      ∂iidPaths (r102MarkedBathSample Γ β K J d) L) =
      ∫ p,r102MarkedFeedAverage (L:=L) Γ β K w F
        (addedFraction n,clone_original_full_overlap_panel β p)
        ∂iidPaths (clonePrimalMarkedDeleted Γ β K J) (L*d) := by
  have := r102_marked_deleted_probability hg hb K J
  have := r102_marked_ring_probability hg hb K
  let G (z : (Fin (L*d)→History n)×SpinDraw L d) :=
    ((addedFraction n,clone_original_full_overlap_panel β z.1),z.2)
  have g : Measurable G :=
    (measurable_const.prodMk ((show Measurable
      (clone_original_full_overlap_panel (n:=n) (R:=Fin (L*d)) β) from
      Measurable.of_eval fun _=>clone_panel_full_meas ..).comp measurable_fst)).prodMk measurable_snd
  have t : Tame (fun z=>feedResponse β w F (G z)) := pair_tame (feed_tame β w F) g
  have k := separate_iid (clonePrimalMarkedDeleted Γ β K J) (ringLaw Γ β K) L d
  simp_rw [feed_exact β w F]
  rw [←integral_map (φ:=separateRows) (f:=fun z=>feedResponse β w F (G z))
    (separate_meas L d).aemeasurable t.1.aestronglyMeasurable]
  unfold r102MarkedBathSample r102MarkedBeforePair
  rw [k,integral_prod _ (tame_int t)]
  rfl

#print axioms SK.r102_marked_data_law_identity
#print axioms SK.r102_marked_feed_cont
#print axioms SK.r102_freeze_marked_bath
end SK
