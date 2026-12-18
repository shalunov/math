module

public import FrozenWarmEntropy

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

def warmDefect (L : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
  ∫ z : ℝ×ℝ, powerLoss p (dprob ν z.1 z.2) ∂(clockMeasure L).prod (clockMeasure L)

def fullMeanProduct (L : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
  ∫ r, totalMinus (clockMeasure L) (alignedSign L) p r ∂iid ν p

theorem warmDefect_nonneg {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    0≤warmDefect L p ν := by
  unfold warmDefect powerLoss
  apply integral_nonneg
  intro z
  have h := (prob_bounds hL ν z.1 z.2).2.1
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith [h.2.trans hα]) (by linarith [h.1]))

theorem product_full_row {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2)
    (hrow : ∀ t, (L/2)*powerLoss p (mprob L ν t) ≤
       ∫ s, powerLoss p (dprob ν s t) ∂clockMeasure L) :
    L*fullMeanProduct L p ν≤warmDefect L p ν := by
  let V := clockMeasure L
  have hm1 : Measurable (fun t => powerLoss p (mprob L ν t)) :=
    measurable_const.sub ((measurable_const.sub (measurable_const.mul (mprob_meas L ν))).pow_const _)
  have hm2 : Measurable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) :=
    measurable_const.sub ((measurable_const.sub (measurable_const.mul (dprob_meas ν))).pow_const _)
  have mi1 : Integrable (fun t => powerLoss p (mprob L ν t)) V := by
    apply integrable_bit_general hm1
    intro t
    have h := (prob_bounds hL ν t t).1
    have hb : 0≤1-2*mprob L ν t := by linarith [h.2.trans hα]
    unfold powerLoss
    exact ⟨sub_nonneg.mpr (pow_le_one₀ hb (by linarith [h.1])),by linarith [pow_nonneg hb p]⟩
  have mi2 : Integrable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) (V.prod V) := by
    apply integrable_bit_general hm2
    intro z
    have h := (prob_bounds hL ν z.1 z.2).2.1
    have hb : 0≤1-2*dprob ν z.1 z.2 := by linarith [h.2.trans hα]
    unfold powerLoss
    exact ⟨sub_nonneg.mpr (pow_le_one₀ hb (by linarith [h.1])),by linarith [pow_nonneg hb p]⟩
  have hh : (∫ t, (L/2)*powerLoss p (mprob L ν t) ∂V) ≤
      ∫ t, ∫ s, powerLoss p (dprob ν s t) ∂V ∂V :=
    integral_mono (mi1.const_mul _) mi2.integral_prod_right hrow
  rw [integral_const_mul,← integral_prod_symm _ mi2] at hh
  have he := first_loss_product (C:=Icc (0:ℝ) L) subset_rfl ν p
  change (∫ t, powerLoss p (mprob L ν t) ∂V) = 2*fullMeanProduct L p ν at he
  rw [he] at hh
  change (L/2)*(2*fullMeanProduct L p ν) ≤ warmDefect L p ν at hh
  nlinarith only [hh]

theorem split_product_expectation {L : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hBI : B⊆Icc 0 L)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (p : ℕ) :
    fullMeanProduct L p ν =
      (∫ r, totalMinus (volume.restrict B) (alignedSign L) p r ∂iid ν p) +
      (∫ r, totalMinus (volume.restrict (Icc 0 L\B)) (alignedSign L) p r ∂iid ν p) := by
  let V := volume.restrict B
  let W := volume.restrict (Icc (0:ℝ) L \ B)
  have hV : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hBI).trans_lt measure_Icc_lt_top))
  have hW : IsFiniteMeasure W :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono (sdiff_subset : Icc (0:ℝ) L\B⊆Icc 0 L)).trans_lt measure_Icc_lt_top))
  unfold fullMeanProduct
  rw [← sum_split_clock hB hBI]
  change (∫ r, totalMinus (V+W) (alignedSign L) p r ∂iid ν p) = _
  simp_rw [totalMinus_add V W _ p (aligned_meas L) (aligned_abs L)]
  rw [integral_add (totalMinus_int ν V _ p (aligned_meas L) (aligned_abs L))
    (totalMinus_int ν W _ p (aligned_meas L) (aligned_abs L))]

theorem warm_deleted_limits {L τ : ℝ} (hL : 0<L) (hτ : 0<τ) (hτ' : τ<1/4)
    (ν : ℕ → Measure Paper3.Loop) [∀ p, IsProbabilityMeasure (ν p)]
    (hα : ∀ᶠ p in atTop, actProb (ν p)≤1/2)
    (hS : Tendsto (fun p=>warmDefect L p (ν p)) atTop (𝓝 0))
    (hrow : ∀ᶠ p in atTop, ∀ t,
        (L/2)*powerLoss p (mprob L (ν p) t) ≤
          ∫ s,powerLoss p (dprob (ν p) s t) ∂clockMeasure L) :
    Tendsto (fun p=>volume.real (deleteClock L p τ (ν p))) atTop (𝓝 0) ∧
    Tendsto (fun p : ℕ => (p:ℝ)*keptMean L p τ (ν p)) atTop (𝓝 0) := by
  let B p := deleteClock L p τ (ν p)
  let C p := Icc (0:ℝ) L \ B p
  let Eb p := ∫ r, totalMinus (volume.restrict (B p)) (alignedSign L) p r ∂iid (ν p) p
  let Ec p := ∫ r, totalMinus (volume.restrict (C p)) (alignedSign L) p r ∂iid (ν p) p
  have hF : Tendsto (fun p=>fullMeanProduct L p (ν p)) atTop (𝓝 0) := by
    have hT : Tendsto (fun p=>warmDefect L p (ν p)/L) atTop (𝓝 0) := by simpa using hS.div_const L
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · exact Eventually.of_forall fun _=> integral_nonneg (fun r=>
        (totalMinus_range (clockMeasure L) _ _ (aligned_meas L) (aligned_abs L) r).1)
    · filter_upwards [hα,hrow] with p hp hr
      apply (le_div_iff₀ hL).mpr
      rw [mul_comm]
      exact product_full_row hL p (ν p) hp hr
  have hbC (p : ℕ) : B p⊆Icc 0 L := inter_subset_left
  have hcC (p : ℕ) : C p⊆Icc 0 L := sdiff_subset
  have hE (p : ℕ) : fullMeanProduct L p (ν p)=Eb p+Ec p :=
    split_product_expectation (deleteClock_meas L p τ (ν p)) (hbC p) (ν p) p
  have hnon {D : Set ℝ} (hD : D⊆Icc 0 L) (p : ℕ) : 0≤
      ∫ r, totalMinus (volume.restrict D) (alignedSign L) p r ∂iid (ν p) p := by
    have hfin : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hD).trans_lt measure_Icc_lt_top))
    exact integral_nonneg (fun r=> (totalMinus_range (volume.restrict D) _ p (aligned_meas L) (aligned_abs L) r).1)
  have hEb : Tendsto Eb atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
      (Eventually.of_forall fun p=> hnon (hbC p) p)
      (Eventually.of_forall fun p=> (le_add_of_nonneg_right (hnon (hcC p) p)).trans_eq (hE p).symm)
  have hEc : Tendsto Ec atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
      (Eventually.of_forall fun p=> hnon (hcC p) p)
      (Eventually.of_forall fun p=> (le_add_of_nonneg_left (hnon (hbC p) p)).trans_eq (hE p).symm)
  constructor
  · let t := (1-Real.exp (-2*τ))/2
    have ht : 0<t := half_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hT : Tendsto (fun p=>Eb p/t) atTop (𝓝 0) := by simpa using hEb.div_const t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · exact Eventually.of_forall fun _=>measureReal_nonneg
    · filter_upwards [hα,eventually_gt_atTop 0] with p ha hp
      have h := first_deleted_lower (τ:=τ) hL hp (ν p) ha
      change (1-Real.exp (-2*τ))*volume.real (B p)/2≤Eb p at h
      apply (le_div_iff₀ ht).mpr
      dsimp [t]
      linarith
  · let t := 1-4*τ
    have ht : 0<t := by dsimp [t]; linarith
    have hT : Tendsto (fun p=>Ec p/t) atTop (𝓝 0) := by simpa using hEc.div_const t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · exact Eventually.of_forall fun p=> mul_nonneg (Nat.cast_nonneg p)
        (integral_nonneg fun z=> (minorOcc_half hL.le (hcC p) z).1)
    · filter_upwards [hα,eventually_gt_atTop 0] with p ha hp
      have h := first_kept_lower hL hτ.le hp (ν p) ha
      change (1-4*τ)*(p:ℝ)*keptMean L p τ (ν p)≤Ec p at h
      apply (le_div_iff₀ ht).mpr
      dsimp [t]
      linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.warm_deleted_limits
