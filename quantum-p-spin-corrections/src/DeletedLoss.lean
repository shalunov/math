module

public import UnfrozenRows

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 180000
attribute [local irreducible] rprob dprob mprob actProb

def deletion (L : ℝ) (p : ℕ) (τ : ℝ) (ν : Measure Paper3.Loop) :=
    Icc (0:ℝ) L ∩ {t | τ/(p:ℝ)<mprob L ν t}

def lossRow (p : ℕ) (ν : Measure Paper3.Loop) (μ : Measure ℝ) (t : ℝ) :=
    ∫ s, powerLoss p (dprob ν s t) ∂μ

def fullLoss (L : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
    (∫ t, lossRow p ν (clockMeasure L) t ∂clockMeasure L)/4

def rowCharge (L τ : ℝ) : ℝ := L*(1-Real.exp (-2*τ))/8

theorem rowCharge_pos {L τ : ℝ} (hL : 0<L) (ht : 0<τ) : 0<rowCharge L τ := by
  dsimp [rowCharge]
  exact div_pos (mul_pos hL (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) (by norm_num)

theorem deletion_meas (L : ℝ) (p : ℕ) (τ : ℝ) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    MeasurableSet (deletion L p τ ν) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const (mprob_meas L ν))

theorem force_meas (p : ℕ) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    Measurable (fun z : ℝ × ℝ => powerLoss p (dprob ν z.2 z.1)) := by
  unfold powerLoss
  exact measurable_const.sub ((measurable_const.sub
    (measurable_const.mul ((dprob_meas ν).comp measurable_swap))).pow_const _)

theorem loss_integrable_inner {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun s=>powerLoss p (dprob ν s t)) μ :=
  integrable_bit_general (μ:=μ) ((force_meas p ν).comp (measurable_const.prodMk measurable_id))
    (fun s=>⟨powerLoss_nonneg (prob_bounds hL ν s t).2.1.1 ((prob_bounds hL ν s t).2.1.2.trans hα),
      powerLoss_le_one ((prob_bounds hL ν s t).2.1.2.trans hα)⟩)

theorem row_nonneg {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) (μ : Measure ℝ) (t : ℝ) :
    0≤lossRow p ν μ t :=
  integral_nonneg (fun s=>powerLoss_nonneg (prob_bounds hL ν s t).2.1.1
    ((prob_bounds hL ν s t).2.1.2.trans hα))

theorem loss_integrable_row {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) (μ μouter : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure μouter] : Integrable (lossRow p ν μ) μouter := by
  have hm : Measurable (lossRow p ν μ) :=
    (force_meas p ν).stronglyMeasurable.integral_prod_right'.measurable
  apply Integrable.of_bound hm.aestronglyMeasurable (μ.real univ)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (row_nonneg hL p ν hα μ t)]
  calc
    lossRow p ν μ t ≤ ∫ _s, (1:ℝ) ∂μ :=
      integral_mono (loss_integrable_inner hL p ν hα μ t) (integrable_const _)
        (fun s=>powerLoss_le_one ((prob_bounds hL ν s t).2.1.2.trans hα))
    _ = _ := by simp

theorem fullLoss_nonneg {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) : 0≤fullLoss L p ν :=
  div_nonneg (integral_nonneg (row_nonneg hL p ν hα _)) (by norm_num)

theorem badRow_lower {L τ : ℝ} (hL : 0<L) {p : ℕ} (hp : 0<p)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2)
    {t : ℝ} (ht : t ∈ deletion L p τ ν) :
    4*rowCharge L τ ≤ lossRow p ν (clockMeasure L) t := by
  have hpos : 0<(p:ℝ) := by exact_mod_cast hp
  have h := (div_lt_iff₀ hpos).mp ht.2
  have hh := loss_far ((prob_bounds hL ν t t).1.2.trans hα)
    (show τ≤(p:ℝ)*mprob L ν t by nlinarith)
  have hg := probability_row_lower hL p ν hα t
  have hx := mul_le_mul_of_nonneg_left hh (show 0≤L/2 by positivity)
  unfold rowCharge lossRow
  nlinarith [hx.trans hg]

/-- The exact article loss estimate. The bad rows and good square are
    disjoint; no estimate of the remaining rectangles is spent. -/
theorem deleted_loss_bound {L τ : ℝ} (hL : 0<L) (htau : τ<1/4) {p : ℕ} (hp : 0<p)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    let B := deletion L p τ ν
    let C := Icc (0:ℝ) L \ B
    let ell := volume.real C
    rowCharge L τ*volume.real B +
      (p:ℝ)*(1-4*τ)*(∫ w, occFold C w*(ell-occFold C w) ∂ν) ≤ fullLoss L p ν := by
  let I := Icc (0:ℝ) L
  let B := deletion L p τ ν
  let C := I \ B
  let ell := volume.real C
  let μ := clockMeasure L
  let μB : Measure ℝ := volume.restrict B
  let μC : Measure ℝ := volume.restrict C
  let a := 1-4*τ
  have ha : 0≤a := by dsimp [a]; linarith
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  have hBI : B⊆I := inter_subset_left
  have hCI : C⊆I := sdiff_subset
  have hB : MeasurableSet B := deletion_meas L p τ ν
  have hC : MeasurableSet C := measurableSet_Icc.diff hB
  haveI : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono hBI).trans_lt measure_Icc_lt_top))
  haveI : IsFiniteMeasure μC := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono hCI).trans_lt measure_Icc_lt_top))
  have hsplit : μB+μC=μ := by
    have h := Measure.restrict_add_restrict_compl (μ:=μ) hB
    unfold μ clockMeasure at h
    rw [Measure.restrict_restrict hB,Measure.restrict_restrict hB.compl,inter_eq_left.mpr hBI,
      inter_comm] at h
    exact h
  have hfull : 4*fullLoss L p ν =
      (∫ t, lossRow p ν μ t ∂μB) + ∫ t, lossRow p ν μ t ∂μC := by
    unfold fullLoss
    change 4*((∫ t,lossRow p ν μ t ∂μ)/4)=_
    have he := integral_add_measure (loss_integrable_row hL p ν hα μ μB)
      (loss_integrable_row hL p ν hα μ μC)
    rw [hsplit] at he
    rw [← he]
    ring
  have hBad : 4*rowCharge L τ*volume.real B ≤ ∫ t, lossRow p ν μ t ∂μB := by
    have h : ∀ᵐ t ∂μB, 4*rowCharge L τ ≤ lossRow p ν μ t :=
      (ae_restrict_mem hB).mono (fun t ht=>badRow_lower hL hp ν hα ht)
    have hi := integral_mono_ae (integrable_const _) (loss_integrable_row hL p ν hα μ μB) h
    simpa [μB,Measure.real,mul_comm,mul_left_comm,mul_assoc] using hi
  let D : ℝ → ℝ := fun t => ∫ s, dprob ν s t ∂μC
  have hdi (t : ℝ) : Integrable (fun s=>dprob ν s t) μC :=
    integrable_bit_general ((dprob_meas ν).comp (measurable_id.prodMk measurable_const))
      (fun s=>⟨(prob_bounds hL ν s t).2.1.1,
        ((prob_bounds hL ν s t).2.1.2.trans hα).trans (by norm_num)⟩)
  have hD : Integrable D μC := by
    have hdm : Measurable D := ((dprob_meas ν).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    apply Integrable.of_bound hdm.aestronglyMeasurable (μC.real univ)
    apply Eventually.of_forall
    intro t
    have hpos : 0≤D t := integral_nonneg (fun s=>(prob_bounds hL ν s t).2.1.1)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    calc
      D t ≤ ∫ _s, (1:ℝ) ∂μC := integral_mono (hdi t) (integrable_const _)
        (fun s=>((prob_bounds hL ν s t).2.1.2.trans hα).trans (by norm_num))
      _ = _ := by simp
  have hGood : (2*(p:ℝ)*a)*(∫ t,D t∂μC) ≤ ∫ t,lossRow p ν μ t∂μC := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hD.const_mul _) (loss_integrable_row hL p ν hα μ μC)
    filter_upwards [ae_restrict_mem hC] with t ht
    have hx : mprob L ν t≤τ/(p:ℝ) := le_of_not_gt (fun h=>ht.2 ⟨ht.1,h⟩)
    have hm : ∀ᵐ s ∂μC, 2*(p:ℝ)*a*dprob ν s t ≤ powerLoss p (dprob ν s t) := by
      filter_upwards [ae_restrict_mem hC] with s hs
      have hy : mprob L ν s≤τ/(p:ℝ) := le_of_not_gt (fun h=>hs.2 ⟨hs.1,h⟩)
      have hsum := (prob_bounds hL ν s t).2.2.2
      have hb : (p:ℝ)*dprob ν s t≤2*τ := by
        rw [mul_comm]
        apply (le_div_iff₀ hp0).mp
        calc dprob ν s t≤_ := hsum
             _≤τ/(p:ℝ)+τ/(p:ℝ) := add_le_add hy hx
             _=_ := by rw [←add_div]; ring_nf
      exact loss_near (prob_bounds hL ν s t).2.1.1 ((prob_bounds hL ν s t).2.1.2.trans hα) hb
    have h0 := integral_mono_ae ((hdi t).const_mul _) (loss_integrable_inner hL p ν hα μC t) hm
    rw [integral_const_mul] at h0
    refine h0.trans ?_
    exact integral_mono_measure (Measure.restrict_mono hCI le_rfl)
      (Eventually.of_forall (fun s=>powerLoss_nonneg (prob_bounds hL ν s t).2.1.1
          ((prob_bounds hL ν s t).2.1.2.trans hα)))
      (loss_integrable_inner hL p ν hα μ t)
  have hsq : (∫ t, D t ∂μC) = 2*∫ w,occFold C w*(ell-occFold C w) ∂ν :=
    disagreement_square (L:=L) hCI ν
  rw [hsq] at hGood
  change rowCharge L τ*volume.real B +
      (p:ℝ)*a*(∫ w,occFold C w*(ell-occFold C w) ∂ν) ≤ _
  nlinarith [add_le_add hBad hGood,hfull]

end Paper3.UnfrozenUpper
