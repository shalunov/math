module

public import QuantumScoreKernel
public import QuantumEq7Actual
public import QuantumTaylorMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum
open Paper3.FreePair.Circle
open JumpVariance

noncomputable def score (β Γ : ℝ) (p : ℕ) (w : Paper3.Loop) : ℝ :=
  -(p:ℝ) * ∫ r in (0:ℝ)..β/2, (c β Γ r)^(p-1) * F β r w

noncomputable def scaledKernel (β Γ : ℝ) (p : ℕ) (w : Paper3.Loop) : ℝ → ℝ :=
  (Ioc (0:ℝ) ((p:ℝ)*β/2)).indicator
     (fun x => (p:ℝ)*((c β Γ (x/p))^(p-1)*F β (x/p) w))

lemma circle_meas (β : ℝ) : Measurable (fun z : ℝ × ℝ => shifted β z.1 z.2) := by
  have ha : Measurable (fun z : ℝ × ℝ => z.2+z.1) := measurable_snd.add measurable_fst
  exact Measurable.ite (measurableSet_le ha measurable_const) ha (ha.sub_const β)

lemma F_joint_meas (β : ℝ) : Measurable (fun z : Paper3.Loop × ℝ => F β z.2 z.1) := by
  unfold F
  have h1 : Measurable (fun z : (Paper3.Loop × ℝ) × ℝ => shifted β z.1.2 z.2) :=
    (circle_meas β).comp (measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable (fun z : (Paper3.Loop × ℝ) × ℝ =>
      (1-Paper3.FreePair.pair z.1.1 (z.2,shifted β z.1.2 z.2))/2) :=
    (measurable_const.sub
      (Paper3.FreePair.pair_meas.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk h1)))).div_const _
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma score_meas (β Γ : ℝ) (p : ℕ) : Measurable (score β Γ p) := by
  have hc : Continuous (c β Γ) := continuous_iff_continuousAt.mpr
    (fun x => (deriv_c β Γ x).continuousAt)
  have h : Measurable (fun z : Paper3.Loop × ℝ => (c β Γ z.2)^(p-1)*F β z.2 z.1) :=
    (((hc.measurable.comp measurable_snd).pow_const _).mul (F_joint_meas β))
  unfold score
  simp only [intervalIntegral]
  exact (h.stronglyMeasurable.integral_prod_right'.measurable.sub
    h.stronglyMeasurable.integral_prod_right'.measurable).const_mul _

lemma scaledKernel_meas (β Γ : ℝ) (p : ℕ) (w : Paper3.Loop) :
    Measurable (scaledKernel β Γ p w) := by
  have hc : Continuous (c β Γ) := continuous_iff_continuousAt.mpr
    (fun x => (deriv_c β Γ x).continuousAt)
  exact ((((hc.measurable.comp (measurable_id.div_const _)).pow_const _).mul
    ((F_joint_meas β).comp (measurable_const.prodMk (measurable_id.div_const _)))).const_mul
      _).indicator measurableSet_Ioc

lemma F_nonneg (β r : ℝ) (w : Paper3.Loop) : 0 ≤ F β r w := by
  rw [←QuantumLocal.actual_arc_integral]
  exact integral_nonneg (fun t => by unfold QuantumLocal.mismatch; split <;> norm_num)

lemma score_scaled_eq {β : ℝ} (Γ : ℝ) (hβ : 0≤β) {p : ℕ} (hp : 0<p)
    (w : Paper3.Loop) :
    (p:ℝ)*score β Γ p w = -(∫ x in Ioi (0:ℝ), scaledKernel β Γ p w x) := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  unfold scaledKernel
  rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show Ioc (0:ℝ) ((p:ℝ)*β/2) ⊆ Ioi 0 from Ioc_subset_Ioi_self),
      ← intervalIntegral.integral_of_le (show 0≤(p:ℝ)*β/2 by positivity),
      intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_div
    (f := fun r => (c β Γ r)^(p-1)*F β r w)
    (a := (0:ℝ)) (b := (p:ℝ)*β/2) hp'.ne'
  rw [zero_div,show (p:ℝ)*β/2/(p:ℝ)=β/2 by field_simp,smul_eq_mul] at h
  rw [h]
  unfold score
  ring

lemma p_cast_sub_half {p : ℕ} (hp : 2≤p) : (p:ℝ)/2 ≤ ((p-1:ℕ):ℝ) := by
  rw [Nat.cast_sub (show 1≤p by omega)]
  have h : 2≤(p:ℝ) := by exact_mod_cast hp
  norm_num
  linarith

lemma scaledKernel_bound {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) {p : ℕ} (hp : 2≤p)
    (w : Paper3.Loop) (hw : ∀ r∈Icc 0 β, F β r w ≤ r*J w)
    {x : ℝ} (hx : 0<x) :
    |scaledKernel β Γ p w x| ≤ x*Real.exp (-(kzero β Γ*x))*J w := by
  have hJ : 0 ≤ J w := by unfold J; positivity
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  by_cases h : x ∈ Ioc (0:ℝ) ((p:ℝ)*β/2)
  · have hr : x/(p:ℝ) ∈ Icc 0 (β/2) := by
      refine ⟨div_nonneg hx.le hp0.le, (div_le_iff₀ hp0).2 ?_⟩
      have H := h.2
      nlinarith only [H]
    have hFr := hw (x/(p:ℝ)) ⟨hr.1,hr.2.trans (by linarith)⟩
    have hc := c_exp_upper hβ hΓ hr
    have hpow := pow_le_pow_left₀ (c_pos β Γ _).le hc (p-1)
    rw [← Real.exp_nat_mul] at hpow
    have hpow' : (c β Γ (x/(p:ℝ)))^(p-1) ≤ Real.exp (-(kzero β Γ*x)) := by
      refine hpow.trans (Real.exp_le_exp.2 ?_)
      have hk := kzero_pos hβ hΓ
      have hpp := p_cast_sub_half hp
      have hh := mul_le_mul_of_nonneg_right hpp
         (show 0≤2*kzero β Γ*(x/(p:ℝ)) by positivity)
      have he : ((p:ℝ)/2)*(2*kzero β Γ*(x/(p:ℝ)))=kzero β Γ*x := by field_simp
      rw [he] at hh
      nlinarith only [hh]
    simp only [scaledKernel,indicator_of_mem h]
    rw [abs_of_nonneg (mul_nonneg hp0.le
      (mul_nonneg (pow_nonneg (c_pos β Γ _).le _) (F_nonneg β _ w)))]
    calc
      _ ≤ (p:ℝ)*(Real.exp (-(kzero β Γ*x)) * (x/(p:ℝ)*J w)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow' hFr (F_nonneg β _ w) (Real.exp_pos _).le) hp0.le
      _ = _ := by field_simp [hp0.ne'] <;> ring
  · simp only [scaledKernel,indicator_of_notMem h,abs_zero]
    positivity

lemma scaledKernel_limit_point {β Γ : ℝ} (hβ : 0<β) (w : Paper3.Loop)
    (hFr : Tendsto (fun r => F β r w/r) (𝓝[>] (0:ℝ)) (𝓝 (J w)))
    {x : ℝ} (hx : 0<x) :
    Tendsto (fun p : ℕ => scaledKernel β Γ p w x) atTop
      (𝓝 (x*Real.exp (-(2*κ β Γ*x))*J w)) := by
  have hrT : Tendsto (fun p : ℕ => x/(p:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat x,?_⟩
    filter_upwards [eventually_ge_atTop 1] with p hp
    exact div_pos hx (by exact_mod_cast (by omega : 0<p))
  have hh := hFr.comp hrT
  have h := ((scaled_c_power β Γ x hx).mul hh).const_mul x
  have hmul : x*(Real.exp (-2*κ β Γ*x)*J w) = x*Real.exp (-(2*κ β Γ*x))*J w := by
    rw [show -2*κ β Γ*x = -(2*κ β Γ*x) by ring]
    ring
  rw [hmul] at h
  refine h.congr' ?_
  have hxB : ∀ᶠ p : ℕ in atTop, x ≤ (p:ℝ)*β/2 := by
    have hpT := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by positivity : 0<β/2)
    have H := (tendsto_atTop.1 hpT) x
    simpa only [mul_div_assoc] using H
  filter_upwards [eventually_ge_atTop 1,hxB] with p hp hupper
  have hp' : (p:ℝ)≠0 := by exact_mod_cast (by omega : p≠0)
  rw [scaledKernel,indicator_of_mem (show x ∈ Ioc (0:ℝ) ((p:ℝ)*β/2) from ⟨hx,hupper⟩)]
  change x*((c β Γ (x/(p:ℝ)))^(p-1)*(F β (x/(p:ℝ)) w/(x/(p:ℝ)))) = _
  field_simp [hp',hx.ne']
  <;> ring

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.scaledKernel_bound
#print axioms FiniteOrderHelper.QuantumScore.scaledKernel_limit_point
