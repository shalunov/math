module

public import FrozenProductKept
public import PowerLoss
public import UnfrozenLaw

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

def deleteClock (L : ℝ) (p : ℕ) (τ : ℝ) (ν : Measure Paper3.Loop) : Set ℝ :=
  Icc (0:ℝ) L ∩ {t | τ/(p:ℝ)<mprob L ν t}

theorem deleteClock_meas (L : ℝ) (p : ℕ) (τ : ℝ) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    MeasurableSet (deleteClock L p τ ν) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const (mprob_meas L ν))

theorem first_kept_lower {L τ : ℝ} (hL : 0<L) (ht : 0≤τ) {p : ℕ} (hp : 0<p)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    let C := Icc 0 L \ deleteClock L p τ ν
    (1-4*τ)*(p:ℝ)*(∫ w, minorOcc L C w ∂ν) ≤
      ∫ r, totalMinus (volume.restrict C) (alignedSign L) p r ∂iid ν p := by
  let C := Icc (0:ℝ) L \ deleteClock L p τ ν
  let V := volume.restrict C
  have hCI : C⊆Icc 0 L := sdiff_subset
  have hfin : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hCI).trans_lt measure_Icc_lt_top))
  have hCM : MeasurableSet C := measurableSet_Icc.diff (deleteClock_meas L p τ ν)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hm : Integrable (mprob L ν) V :=
    integrable_bit_general (mprob_meas L ν) (fun t =>
      ⟨(prob_bounds hL ν t t).1.1, ((prob_bounds hL ν t t).1.2.trans hα).trans (by norm_num)⟩)
  have hpow (t : ℝ) : 0≤(1-2*mprob L ν t)^p ∧ (1-2*mprob L ν t)^p≤1 := by
    obtain ⟨h₁,h₂⟩ := (prob_bounds hL ν t t).1
    have hh : 0≤1-2*mprob L ν t := by linarith [h₂.trans hα]
    exact ⟨pow_nonneg hh _,pow_le_one₀ hh (by linarith)⟩
  have hl : Integrable (fun t => powerLoss p (mprob L ν t)) V := by
    apply integrable_bit_general
      (measurable_const.sub ((measurable_const.sub (measurable_const.mul (mprob_meas L ν))).pow_const _))
    intro t
    change 0≤1-(1-2*mprob L ν t)^p ∧ 1-(1-2*mprob L ν t)^p≤1
    constructor <;> linarith [(hpow t).1,(hpow t).2]
  have h : (∫ t, (2*(p:ℝ)*(1-4*τ))*mprob L ν t ∂V) ≤
      ∫ t, powerLoss p (mprob L ν t) ∂V := by
    apply integral_mono_ae (hm.const_mul _) hl
    filter_upwards [ae_restrict_mem (μ:=volume) hCM] with t htc
    have hz : mprob L ν t≤τ/(p:ℝ) := by
      by_contra! hn
      exact htc.2 ⟨htc.1,hn⟩
    have hlt : (p:ℝ)*mprob L ν t≤2*τ := by
      have hh := (le_div_iff₀ hp').mp hz
      nlinarith
    exact loss_near (prob_bounds hL ν t t).1.1 ((prob_bounds hL ν t t).1.2.trans hα) hlt
  rw [integral_const_mul, ← minorOcc_expectation hCI ν] at h
  have he := first_loss_product hCI ν p
  change (∫ t, powerLoss p (mprob L ν t) ∂V) =
    2*(∫ r, totalMinus V (alignedSign L) p r ∂iid ν p) at he
  rw [he] at h
  dsimp only
  nlinarith

theorem first_deleted_lower {L τ : ℝ} (hL : 0<L) {p : ℕ} (hp : 0<p)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    let B := deleteClock L p τ ν
    (1-Real.exp (-2*τ))*volume.real B/2 ≤
      ∫ r, totalMinus (volume.restrict B) (alignedSign L) p r ∂iid ν p := by
  let B := deleteClock L p τ ν
  let V := volume.restrict B
  have hBI : B⊆Icc 0 L := inter_subset_left
  have hfin : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hBI).trans_lt measure_Icc_lt_top))
  have hBM : MeasurableSet B := deleteClock_meas L p τ ν
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hpow (t : ℝ) : 0≤(1-2*mprob L ν t)^p ∧ (1-2*mprob L ν t)^p≤1 := by
    obtain ⟨h₁,h₂⟩ := (prob_bounds hL ν t t).1
    have hh : 0≤1-2*mprob L ν t := by linarith [h₂.trans hα]
    exact ⟨pow_nonneg hh _,pow_le_one₀ hh (by linarith)⟩
  have hl : Integrable (fun t => powerLoss p (mprob L ν t)) V := by
    apply integrable_bit_general
      (measurable_const.sub ((measurable_const.sub (measurable_const.mul (mprob_meas L ν))).pow_const _))
    intro t
    change 0≤1-(1-2*mprob L ν t)^p ∧ 1-(1-2*mprob L ν t)^p≤1
    constructor <;> linarith [(hpow t).1,(hpow t).2]
  have h : (∫ _t, (1-Real.exp (-2*τ)) ∂V) ≤
      ∫ t, powerLoss p (mprob L ν t) ∂V := by
    apply integral_mono_ae (integrable_const _) hl
    filter_upwards [ae_restrict_mem (μ:=volume) hBM] with t ht
    have ht' := (div_lt_iff₀ hp').mp ht.2
    exact loss_far ((prob_bounds hL ν t t).1.2.trans hα) (by linarith)
  have he := first_loss_product hBI ν p
  change (∫ t, powerLoss p (mprob L ν t) ∂V) =
    2*(∫ r, totalMinus V (alignedSign L) p r ∂iid ν p) at he
  rw [he,integral_const,smul_eq_mul] at h
  have hh : V.real univ = volume.real B := by simp [V,measureReal_def]
  rw [hh] at h
  dsimp only
  linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.first_kept_lower
#print axioms Paper3.FrozenShort.first_deleted_lower
