module

public import SKSlabHeat18
public import SKR102LabeledSlabCells

@[expose] public section


noncomputable section
open Micro Set Filter MeasureTheory
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {J : Type} [Fintype J] {N p q : ℕ} {Ω : J → ℝ}

theorem returned (x : Cube N) (l r : ℕ → Fin N) (p q : ℕ) :
    x = r102FollowLabeledFlips (r102FollowLabeledFlips x l p) r q ↔
      ∀ j,Even (r102LabelHits (fun i : Fin p => l i.val) j) ↔
        Even (r102LabelHits (fun i : Fin q => r i.val) j) := by
  rw [eq_comm,←r102_labeled_twoSlab_closure x _ _ 0]
  suffices h : r102FollowLabeledFlips (r102FollowLabeledFlips x l p) r q =
    finish x (p+q) (r102LabeledTape (p+q)
      (Fin.append (fun i : Fin p => l i.val) (fun i : Fin q => r i.val)) 0) by rw [h]
  funext j
  rw [←r102_labeled_finish_eq_fixed_word _ r (0 : Fin q → ℝ),
      ←r102_labeled_finish_eq_fixed_word _ l (0 : Fin p → ℝ),
      r102_labeled_finish_bit,r102_labeled_finish_bit,r102_labeled_finish_bit,
      r102_labelHits_append,spinAfter_join_exact]

theorem gap_clock {b : ℝ} {a : Fin p → ℝ}
    (hb : 0<b) (ha : a∈strictAbsoluteCalendar p b) (i : ℕ) :
    r102TraceClockExtend (absoluteCalendarGaps p b a) i = (r102PositiveSlabGaps hb ha i : ℝ) := by
  unfold r102TraceClockExtend r102PositiveSlabGaps
  split <;> rfl

def oneSector (hΩ : ∀ j,0<Ω j) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d : ℕ → {t : ℝ // 0<t}) (l : ℕ → Fin N) (k : ℕ) (x : Cube N) (v : FiniteBathFock J) :=
  let u := r102FollowLabeledFlips x l
  r102FrozenOscillatorWord hΩ U (fun i => r102SiteForce Ω g site (u i)) (fun i => E (u i)) d v k

def applied (hΩ : ∀ j,0<Ω j) (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d : ℕ → {t : ℝ // 0<t}) (l : ℕ → Fin N) (k : ℕ) :=
  r102IndexedHeatWord (fun i => r102OriginalUnperturbedSlabHeat hΩ g site E (d i))
    (r102TraceLabelInsertions (r102LabeledSpinFlip (J:=J)) (fun i : Fin k => l i.val)) k

/-- A fixed two-slab matrix element on the original occupation basis. -/
theorem occupation_entry (hΩ : ∀ j,0<Ω j) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (l r : ℕ → Fin N) (p q : ℕ) (x : Cube N) (z : J → ℕ) :
    ⟪r102CommonSpinOccupationBasis (x,z),applied hΩ g' site E e r q
      (applied hΩ g site E d l p (r102CommonSpinOccupationBasis (x,z)))⟫_ℝ =
    if (∀ j,Even (r102LabelHits (fun i : Fin p => l i.val) j) ↔
        Even (r102LabelHits (fun i : Fin q => r i.val) j)) then
      ⟪lp.single 2 z (1:ℝ),oneSector hΩ U g' site E e r q (r102FollowLabeledFlips x l p)
        (oneSector hΩ U g site E d l p x (lp.single 2 z 1))⟫_ℝ else 0 := by
  simp only [r102_common_spin_occupation_basis_at,lp.inner_single_left,Real.inner_apply,
    one_mul]
  rw [←@r102_cube_bath_section_delta _ _ _ _ (fun a b => Classical.propDecidable (a=b)) x z,applied,applied,
    follow_word hΩ U hU g site E x _ d l p,follow_word hΩ U hU g' site E _ _ e r q,
    r102_cube_bath_section_at]
  simp only [returned,oneSector]
  have hD : (fun a b : J → ℕ => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (J → ℕ)) := Subsingleton.elim _ _
  rw [hD]

def labels (hn : 0<N) (l : Fin p → Fin N) (i : ℕ) : Fin N :=
  if hi : i<p then l ⟨i,hi⟩ else ⟨0,hn⟩

theorem labels_on (hn : 0<N) (l : Fin p → Fin N) :
    (fun i : Fin p => labels hn l i.val) = l := by
  funext i
  simp only [labels,dif_pos i.isLt]

def singleWord (hn : 0<N) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N) :=
  ∑' z : J → ℕ,⟪lp.single 2 z (1:ℝ),oneSector hΩ U g' site E e (labels hn r) q
    (r102FollowLabeledFlips x (labels hn l) p)
    (oneSector hΩ U g site E d (labels hn l) p x (lp.single 2 z 1))⟫_ℝ

def normalizedWord (hΩ : ∀ j,0<Ω j) (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (i : Cube N × (J → ℕ)) : ℝ :=
  let X := r102LabeledSpinFlip (n:=N) (J:=J)
  let a := r102CommonSpinOccupationBasis (n:=N) (J:=J)
  let D := r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g site) h₀
  let D' := r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g' site) h₁
  ⟪a i,r102IndexedHeatWord (fun k => D' (e k)) (r102TraceLabelInsertions X r) q
    (r102IndexedHeatWord (fun k => D (d k)) (r102TraceLabelInsertions X l) p (a i))⟫_ℝ /
    r102FreeBathPartition Ω β

theorem bound_change (hΩ : ∀ j,0<Ω j) (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (h : ∀x,-C≤r102OriginalSlabOffset Ω g E x) :
    r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g site) h =
      r102OriginalUnperturbedSlabHeat hΩ g site E := by
  unfold r102OriginalUnperturbedSlabHeat r102SpinBathSlabHeat
  exact bound_independent _ _ _ _

theorem closed_sum (hn : 0<N) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N) :
    (∑' z,normalizedWord hΩ g g' site E h₀ h₁ β d e l r (x,z)) =
    (if ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) then
      singleWord hn hΩ U g g' site E d e x l r else 0) / r102FreeBathPartition Ω β := by
  have elem (z : J → ℕ) := occupation_entry hΩ U hU g g' site E d e
    (labels hn l) (labels hn r) p q x z
  simp only [applied,labels_on] at elem
  simp only [normalizedWord,bound_change,elem,tsum_div_const]
  by_cases h : ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)
  · simp only [if_pos h,singleWord]
  · simp only [if_neg h,tsum_zero]

theorem word_summable (hΩ : ∀ j,0<Ω j)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (hC : 0≤C) (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (h : orderedClockSum (fun i => (d i : ℝ)) p + orderedClockSum (fun i => (e i : ℝ)) q = β) :
    Summable (normalizedWord hΩ g g' site E h₀ h₁ β d e l r) := by
  let X := r102LabeledSpinFlip (n:=N) (J:=J)
  have H := r102_two_slab_many_body_normalized_abs hΩ r102CommonSpinOccupationBasis
    (r102OriginalUnperturbedSlabBasis Ω g site) (r102OriginalUnperturbedSlabBasis Ω g' site)
    hC h₀ h₁ (r102TraceLabelInsertions X l) (r102TraceLabelInsertions X r)
    (r102_trace_label_norm X r102_labeled_spin_flip_norm_le l)
    (r102_trace_label_norm X r102_labeled_spin_flip_norm_le r)
    (fun i => (d i : ℝ)) (fun i => (e i : ℝ)) (fun i => (d i).property)
    (fun i => (e i).property) p q
  dsimp only at H
  rw [h] at H
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  apply Summable.of_norm
  simpa only [normalizedWord,X,Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,Real.norm_eq_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using hs

def closedValue (hn : 0<N) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (p q : ℕ) :=
  ∑ l : Fin p → Fin N,∑ r : Fin q → Fin N,∑ x : Cube N,
    if ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) then
      singleWord hn hΩ U g g' site E d e x l r else 0

theorem sum_labels (hn : 0<N) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (hC : 0≤C) (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (p q : ℕ)
    (h : orderedClockSum (fun i => (d i : ℝ)) p + orderedClockSum (fun i => (e i : ℝ)) q = β) :
    (∑' i,∑ w : (Fin p → Fin N) × (Fin q → Fin N),
      normalizedWord hΩ g g' site E h₀ h₁ β d e w.1 w.2 i) =
    closedValue hn hΩ U g g' site E d e p q / r102FreeBathPartition Ω β := by
  let W := (Fin p → Fin N) × (Fin q → Fin N)
  let F (w : W) := normalizedWord hΩ g g' site E h₀ h₁ β d e w.1 w.2
  have hs (w : W) : Summable (F w) := word_summable hΩ g g' site E hC h₀ h₁ β d e _ _ h
  rw [Summable.tsum_finsetSum (f:=F) (fun i _ => hs i),Fintype.sum_prod_type]
  unfold closedValue
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  rw [(hs (l,r)).tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun x _ => closed_sum hn hΩ U hU g g' site E h₀ h₁ β d e x l r

variable {n m : ℕ}

theorem absolute_entry (hn : 0<n) (Γ : ℝ) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) {u : Fin p → ℝ} {v : Fin q → ℝ}
    (hu : u∈strictAbsoluteCalendar p s) (hv : v∈strictAbsoluteCalendar q (β-s)) :
    r102FreeBathPartition (rates n w) β *
      (∑' i,entries Γ β G a w hw c r (p,q) i
        (absoluteCalendarGaps p s u) (absoluteCalendarGaps q (β-s) v)) =
    Γ^(p+q) * closedValue hn (rate_pos hw) U (drive n β a w c) (drive n β a w r)
      Prod.fst (energy G) (r102PositiveSlabGaps hs hu) (r102PositiveSlabGaps (sub_pos.mpr ht) hv) p q := by
  have hw' := rate_pos (n:=n) hw
  have Z := r102_original_two_slab_offset_bounds hw' (drive n β a w c) (drive n β a w r)
    (energy G) (energy G)
  have key := sum_labels hn hw' U hU (drive n β a w c) (drive n β a w r) Prod.fst
    (energy G) Z.1 Z.2.1 Z.2.2 β (r102PositiveSlabGaps hs hu)
    (r102PositiveSlabGaps (sub_pos.mpr ht) hv) p q (by
      rw [r102_positive_slab_clock_total,r102_positive_slab_clock_total,add_sub_cancel])
  simp only [entries,r102CubeTraceIntegrand,gap_clock hs hu,gap_clock (sub_pos.mpr ht) hv,
    tsum_mul_left]
  erw [key,mul_left_comm,mul_div_cancel₀ _ (r102_free_bath_partition_pos hw' (hs.trans ht)).ne']

theorem slab_finite (p : ℕ) (s : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin p → ℝ)).restrict (strictAbsoluteCalendar p s)) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono (t:=Icc (0 : Fin p → ℝ) (fun _ => s)) ?_) measure_Icc_lt_top
  intro u hu
  have h := ((strictAbsoluteCalendar_iff p s u).mp hu).1
  exact ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩

theorem inside (p q : ℕ) (β s : ℝ) :
    ∀ᵐ z ∂r102TwoSlabAbsoluteMeasure p q β s,
      z.1 ∈ strictAbsoluteCalendar p s ∧ z.2 ∈ strictAbsoluteCalendar q (β-s) := by
  rw [r102TwoSlabAbsoluteMeasure,Measure.prod_restrict]
  exact ae_restrict_mem ((strictAbsoluteCalendar_measurable p s).prod (strictAbsoluteCalendar_measurable q (β-s)))

def readGaps {p q : ℕ} (β s : ℝ)
    (F : (Fin (p+1) → ℝ) → (Fin (q+1) → ℝ) → ℝ)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :=
  F (absoluteCalendarGaps p s z.1) (absoluteCalendarGaps q (β-s) z.2)

/-- The trace need not have a continuous extension to degenerate gaps. -/
theorem integrated_trace {I : Type} [Countable I] {β s M : ℝ} (hs : 0<s) (ht : s<β)
    (hM : 0≤M) (F : I → (Fin (p+1) → ℝ) → (Fin (q+1) → ℝ) → ℝ)
    (hc : ∀ i,Continuous (Function.uncurry (F i)))
    (hb : ∀ d e,(∀i,0<d i)→(∑ i,d i)=s→(∀i,0<e i)→(∑ i,e i)=β-s→
      (∑' i,ENNReal.ofReal |F i d e|)≤ENNReal.ofReal M) :
    let V := fun z => ∑' i,readGaps β s (F i) z
    let μ := r102TwoSlabAbsoluteMeasure p q β s
    Integrable V μ ∧
      twoSlabCalendarIntegral p q s (β-s) (fun d e => ∑' i,F i d e) = ∫ z,V z ∂μ := by
  intro V μ
  have := slab_finite p s
  have := slab_finite q (β-s)
  have : IsFiniteMeasure μ := by unfold μ r102TwoSlabAbsoluteMeasure; infer_instance
  let G (r : Finset I) (d : Fin (p+1) → ℝ) (e : Fin (q+1) → ℝ) := ∑ i ∈ r,F i d e
  have cG (r : Finset I) : Continuous (Function.uncurry (G r)) :=
    continuous_finsetSum _ (fun i _ => hc i)
  have mG (r : Finset I) : AEStronglyMeasurable (readGaps β s (G r)) μ := by
    apply Continuous.aestronglyMeasurable
    exact (cG r).comp (((absoluteCalendarGaps_continuous p).comp
      (continuous_const (y:=s) |>.prodMk continuous_fst)).prodMk
        ((absoluteCalendarGaps_continuous q).comp ((continuous_const (y:=β-s)).prodMk continuous_snd)))
  have bG (r : Finset I) (d : Fin (p+1) → ℝ) (e : Fin (q+1) → ℝ)
      (hd : ∀i,0<d i) (hdt : (∑ i,d i)=s) (he : ∀i,0<e i) (hes : (∑ i,e i)=β-s) :
      ‖G r d e‖≤M := by
    rw [Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs (fun i=>F i d e) r).trans
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg (F i d e))]
    exact (ENNReal.sum_le_tsum r).trans (hb d e hd hdt he hes)
  have aG (r : Finset I) : ∀ᵐ z ∂μ,‖readGaps β s (G r) z‖ ≤ M := by
    filter_upwards [inside p q β s] with z hz
    exact bG r _ _ (absoluteCalendarGaps_pos p hs hz.1) (absoluteCalendarGaps_total _ _ _)
      (absoluteCalendarGaps_pos q (sub_pos.mpr ht) hz.2) (absoluteCalendarGaps_total _ _ _)
  have cv (d e) (hd : ∀i,0<d i) (hdt : (∑ i,d i)=s) (he : ∀i,0<e i) (hes : (∑ i,e i)=β-s) :
      Tendsto (fun r => G r d e) atTop (𝓝 (∑' i,F i d e)) := by
    have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb d e hd hdt he hes)
    have ht' := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
    have hsum : Summable (fun i => F i d e) := by
      apply Summable.of_norm
      simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,Real.norm_eq_abs,
        ENNReal.toReal_ofReal (abs_nonneg _)] using ht'
    exact hsum.hasSum
  have aV : ∀ᵐ z ∂μ,Tendsto (fun r => readGaps β s (G r) z) atTop (𝓝 (V z)) := by
    filter_upwards [inside p q β s] with z hz
    exact cv _ _ (absoluteCalendarGaps_pos p hs hz.1) (absoluteCalendarGaps_total _ _ _)
      (absoluteCalendarGaps_pos q (sub_pos.mpr ht) hz.2) (absoluteCalendarGaps_total _ _ _)
  constructor
  · apply (integrable_const M).mono' (aestronglyMeasurable_of_tendsto_ae _ mG aV)
    filter_upwards [aV,ae_all_iff.mpr aG] with z hz h
    exact le_of_tendsto hz.norm (Eventually.of_forall h)
  have L := twoSlabCalendarIntegral_tendsto p q hs (sub_pos.mpr ht) hM G
    (fun d e => ∑' i,F i d e) cG bG cv
  have R := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall mG) (Eventually.of_forall aG) (integrable_const M) aV
  refine tendsto_nhds_unique L (R.congr' (Eventually.of_forall fun r => ?_))
  dsimp only
  rw [twoSlabCalendarIntegral_eq_absolute_simplices p q hs.le (sub_pos.mpr ht).le (cG r)]
  exact integral_prod _ ((integrable_const M).mono' (mG r) (aG r))

theorem trace_integrable {β s : ℝ} (hs : 0<s) (ht : s<β)
    (hΩ : ∀ j,0<Ω j) (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    {C : ℝ} (hC : 0≤C) (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (Γ : ℝ) (p q : ℕ) :
    let F := r102CubeTraceIntegrand hΩ r102CommonSpinOccupationBasis
      (r102OriginalUnperturbedSlabBasis Ω g site) (r102OriginalUnperturbedSlabBasis Ω g' site)
      h₀ h₁ r102LabeledSpinFlip Γ β (p,q)
    let V := fun z => ∑' i,readGaps β s (F i) z
    let μ := r102TwoSlabAbsoluteMeasure p q β s
    Integrable V μ ∧
      twoSlabCalendarIntegral p q s (β-s) (fun d e => ∑' i,F i d e) = ∫ z,V z ∂μ := by
  intro F V μ
  let K := r102ManyBodyTraceConstant (Cube N) β C
  have hK := r102_many_body_trace_constant_nonneg (Cube N) β C
  have hB : 0 ≤ K*((p:ℝ)+(q:ℝ)+2)^Fintype.card J := mul_nonneg hK (by positivity)
  refine integrated_trace hs ht (mul_nonneg hB (show 0≤((N:ℝ)*|Γ|)^(p+q) by positivity))
    F (actual_cont hΩ _ _ _ hC h₀ h₁ r102LabeledSpinFlip Γ β (p,q)) ?_
  intro d e hd hdt he hes
  let X := r102LabeledSpinFlip (n:=N) (J:=J)
  let a := r102CommonSpinOccupationBasis (n:=N) (J:=J)
  let b₀ := r102OriginalUnperturbedSlabBasis Ω g site
  let b₁ := r102OriginalUnperturbedSlabBasis Ω g' site
  let A (l : Fin p → Fin N) := r102IndexedHeatWord
    (fun i => r102SpinBathSlabHeat hΩ b₀ h₀ (r102TraceClockExtend d i)) (r102TraceLabelInsertions X l) p
  let B (r : Fin q → Fin N) := r102IndexedHeatWord
    (fun i => r102SpinBathSlabHeat hΩ b₁ h₁ (r102TraceClockExtend e i)) (r102TraceLabelInsertions X r) q
  let R (w : (Fin p → Fin N) × (Fin q → Fin N)) (i : Cube N × (J → ℕ)) :=
      ⟪a i,B w.2 (A w.1 (a i))⟫_ℝ / r102FreeBathPartition Ω β
  apply r102_finite_cube_trace_label_envelope N p q Γ R hB
  intro w
  simpa only [R,A,B,K,r102_trace_clock_extend_sum,hdt,hes,add_sub_cancel] using
    r102_two_slab_many_body_normalized_abs hΩ a b₀ b₁ hC h₀ h₁
      (r102TraceLabelInsertions X w.1) (r102TraceLabelInsertions X w.2)
      (r102_trace_label_norm X r102_labeled_spin_flip_norm_le w.1)
      (r102_trace_label_norm X r102_labeled_spin_flip_norm_le w.2)
      (r102TraceClockExtend d) (r102TraceClockExtend e)
      (r102_trace_clock_extend_positive hd) (r102_trace_clock_extend_positive he) p q

def onCalendar (hn : 0<n) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (p q : ℕ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :=
  if hu : z.1∈strictAbsoluteCalendar p s then
    if hv : z.2∈strictAbsoluteCalendar q (β-s) then
      closedValue hn (rate_pos hw) U (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) (r102PositiveSlabGaps hs hu) (r102PositiveSlabGaps (sub_pos.mpr ht) hv) p q
    else 0
  else 0

def scalarCell (hn : 0<n) (Γ : ℝ) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (p : ℕ × ℕ) :=
  ∫ z,Γ^(p.1+p.2) * onCalendar hn hs ht G a w hw U c r p.1 p.2 z
    ∂r102TwoSlabAbsoluteMeasure p.1 p.2 β s

theorem scalar_cell (hn : 0<n) (Γ : ℝ) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (p q : ℕ) :
    Integrable (fun z => Γ^(p+q) * onCalendar hn hs ht G a w hw U c r p q z)
      (r102TwoSlabAbsoluteMeasure p q β s) ∧
    r102FreeBathPartition (rates n w) β * cell Γ β G a w hw s c r (p,q) =
      scalarCell hn Γ hs ht G a w hw U c r (p,q) := by
  let Z := r102FreeBathPartition (rates n w) β
  let F := entries Γ β G a w hw c r (p,q)
  let V := fun z => ∑' i,readGaps β s (F i) z
  let μ := r102TwoSlabAbsoluteMeasure p q β s
  have W := r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw)
    (drive n β a w c) (drive n β a w r) (energy G) (energy G)
  have B := trace_integrable hs ht (rate_pos hw) (drive n β a w c) (drive n β a w r)
    Prod.fst (energy G) W.1 W.2.1 W.2.2 Γ p q
  have hV : Integrable V μ := B.1
  have eq : (fun z => Z * V z) =ᵐ[μ]
      (fun z => Γ^(p+q) * onCalendar hn hs ht G a w hw U c r p q z) := by
    filter_upwards [inside p q β s] with z hz
    simp only [onCalendar,dif_pos hz.1,dif_pos hz.2]
    exact absolute_entry hn Γ hs ht G a w hw U hU c r hz.1 hz.2
  refine ⟨(hV.const_mul Z).congr eq,?_⟩
  have eq' : cell Γ β G a w hw s c r (p,q) = ∫ z,V z ∂μ := B.2
  rw [eq',←integral_const_mul]
  exact integral_congr_ae eq

def scalarTrace (hn : 0<n) (Γ : ℝ) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (c r : ℝ) :=
  ∑' p,scalarCell hn Γ hs ht G a w hw U c r p

theorem scalar_total (hn : 0<n) (Γ : ℝ) {β s : ℝ} (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) :
    labeledTrace Γ β G a w hw s c r = scalarTrace hn Γ hs ht G a w hw U c r := by
  unfold labeledTrace scalarTrace
  rw [←tsum_mul_left]
  exact tsum_congr fun p => (scalar_cell hn Γ hs ht G a w hw U hU c r p.1 p.2).2

/-- Simultaneous unnormalized thermal identities through the closed
spin words. The Fock transform works for all amplitudes and all cuts. -/
theorem closed_traces (hn : 0<n) (Γ β : ℝ) (G : Sample n)
    (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i) :
    ∃ (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
      (b : ℝ → Frame17 n m) (e : ℝ → Index n m → ℝ),
      (∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z) ∧
      (∀ c,spectral Γ β G a w c (b c) (e c) ∧ IsSelfAdjoint (ham (b c) (e c))) ∧
      ∀ (s : ℝ) (hs : 0<s) (ht : s<β) (c r : ℝ),
        Summable (scalarCell hn Γ hs ht G a w hw U c r) ∧
        (∑' i,Real.exp (-β*e c i)) = scalarTrace hn Γ hs ht G a w hw U c c ∧
        (∑' j,Real.exp (-β*e r j)) = scalarTrace hn Γ hs ht G a w hw U r r ∧
        HasSum (mixedWeight β s (b c) (b r) (e c) (e r)) (scalarTrace hn Γ hs ht G a w hw U c r) := by
  obtain ⟨U,hU,_⟩ := r102_original_unperturbed_slab_common_spatial (n:=n) (rate_pos (n:=n) hw)
  obtain ⟨b,e,h,h'⟩ := chronological_traces hn Γ β G a w hw
  refine ⟨U,b,e,hU,h,?_⟩
  intro s hs ht c r
  obtain ⟨hsum,hc,hr,hcr⟩ := h' s hs ht c r
  have H := scalar_total hn Γ hs ht G a w hw U hU
  refine ⟨?_,hc.trans (H c c),hr.trans (H r r),(H c r) ▸ hcr⟩
  exact (hsum.mul_left (r102FreeBathPartition (rates n w) β)).congr
    (fun p => (scalar_cell hn Γ hs ht G a w hw U hU c r p.1 p.2).2)

end SK.Slab18
end

-- REPORTS
#check SK.Slab18.returned
#print axioms SK.Slab18.returned
#check SK.Slab18.gap_clock
#print axioms SK.Slab18.gap_clock
#check SK.Slab18.occupation_entry
#print axioms SK.Slab18.occupation_entry
#check SK.Slab18.labels_on
#print axioms SK.Slab18.labels_on
#check SK.Slab18.bound_change
#print axioms SK.Slab18.bound_change
#check SK.Slab18.closed_sum
#print axioms SK.Slab18.closed_sum
#check SK.Slab18.word_summable
#print axioms SK.Slab18.word_summable
#check SK.Slab18.sum_labels
#print axioms SK.Slab18.sum_labels
#check SK.Slab18.absolute_entry
#print axioms SK.Slab18.absolute_entry
#check SK.Slab18.slab_finite
#print axioms SK.Slab18.slab_finite
#check SK.Slab18.inside
#print axioms SK.Slab18.inside
#check SK.Slab18.integrated_trace
#print axioms SK.Slab18.integrated_trace
#check SK.Slab18.trace_integrable
#print axioms SK.Slab18.trace_integrable
#check SK.Slab18.scalar_cell
#print axioms SK.Slab18.scalar_cell
#check SK.Slab18.scalar_total
#print axioms SK.Slab18.scalar_total
#check SK.Slab18.closed_traces
#print axioms SK.Slab18.closed_traces
