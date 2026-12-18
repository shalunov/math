module

public import Paper3.NearEnergy
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {s t : ℝ}
def straddle (s t u : ℝ) := if s < u ∧ u ≤ t then (-1:ℝ) else 1

theorem parity_spin (b : Bool) (k : ℕ) :
    pm (xor b (decide (k % 2 = 1))) = pm b * (-1:ℝ)^k := by
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow,Nat.even_iff.mp h];simp
  rw [h.neg_one_pow,Nat.odd_iff.mp h]
  cases b <;> norm_num [pm]

theorem pair_factor (hst : s ≤ t) (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) :
    pair (encode k b u) (s,t) = ∏ i, straddle s t (u i) := by
  unfold pair Paper3.value
  rw [parity_spin,parity_spin,mul_mul_mul_comm]
  rw [show pm (encode k b u).1 * pm (encode k b u).1 = 1 by
    cases b <;> norm_num [pm,encode],one_mul]
  simp only [encode,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rw [prod_fin_eq_prod_range (fun i => straddle s t (u i))]
  apply prod_congr rfl
  intro i hi
  simp only [dif_pos (mem_range.mp hi),straddle]
  split_ifs <;> first | norm_num1;done | exfalso;grind

theorem arc_mean (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) :
    (∫ u, straddle s t u ∂clock β) = β-2*(t-s) := by
  let A := Set.Ioc s t
  have hm : MeasurableSet A := measurableSet_Ioc
  have h₁ : (clock β).real A = t-s := by
    rw [Measure.real_def,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left
      (show A ⊆ Set.Icc (0:ℝ) β from fun x hx =>
        ⟨hs.trans hx.1.le,hx.2.trans ht⟩)]
    exact Real.volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hst))
  have h₂ : (clock β).real Set.univ = β := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal (hs.trans (hst.trans ht))]
  have he : straddle s t = fun u => 1 - A.indicator (fun _ => (2:ℝ)) u := by
    funext u
    by_cases h : s < u ∧ u ≤ t <;> simp [A,straddle,Set.indicator,Set.mem_Ioc,h];ring
  rw [he,integral_sub (integrable_const _) ((integrable_const _).indicator hm),
    integral_const,h₂,integral_indicator hm,setIntegral_const,h₁,smul_eq_mul,smul_eq_mul]
  ring

theorem cube_corr (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) (k : ℕ) (b : Bool) :
    (∫ w, pair w (s,t) ∂(cube β k).map (encode k b)) = (β-2*(t-s))^(2*k) := by
  rw [integral_map (encode_meas _ _).aemeasurable (pair_site _).meas.aestronglyMeasurable]
  simp_rw [pair_factor hst]
  rw [cube,integral_fintype_prod_eq_prod (fun _ => straddle s t)]
  simp only [arc_mean hs hst ht,prod_const,card_univ,Fintype.card_fin]
end Paper3.Lap
