module

public import Paper3.SeparateTimes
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
variable {m : Measure Loop} [IsFiniteMeasure m]
theorem test_open (hm : 0 < m.real Set.univ) {U : Set (ℕ → ℝ)} (hu : IsOpen U)
    (hc : Uᶜ.Nonempty) (hp : 0 < m (code ⁻¹' U)) :
    ∃ f, Test f ∧ 0 < avg m (f ∘ code) ∧ ∀ x ∉ U, f x = 0 := by
  let f := fun x => min 1 (Metric.infDist x Uᶜ)
  have hn (x) : 0 ≤ f x := le_min zero_le_one Metric.infDist_nonneg
  have ht : Test f := by
    refine ⟨fun x => (abs_of_nonneg (hn x)).trans_le (min_le_left _ _),?_⟩
    simpa only [max_eq_right (show (0:NNReal) ≤ 1 by norm_num)] using
      (LipschitzWith.const (1:ℝ)).min (Metric.lipschitz_infDist_pt Uᶜ)
  refine ⟨f,ht,?_,fun x hx => by
    simp [f,Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]⟩
  have hb : B (f ∘ code) := B.of_bound (ht.2.continuous.measurable.comp code_meas)
    fun _ => ht.1 _
  apply div_pos _ hm
  apply (integral_pos_iff_support_of_nonneg (f:=f ∘ code) (fun x => hn (code x)) (hb.int m)).mpr
  refine hp.trans_le (measure_mono ?_)
  intro x hx
  exact (lt_min zero_lt_one ((hu.isClosed_compl.notMem_iff_infDist_pos hc).mp
    (show code x ∉ Uᶜ from not_not.mpr hx))).ne'

theorem time_gap (hm : 0 < m.real Set.univ) {U : Set (ℕ → ℝ)} (hu : IsOpen U)
    (hc : Uᶜ.Nonempty) (hp : 0 < m (code ⁻¹' U))
    (z : Time) (b : ℝ) (hb : |b| = 1) (hz : ∀ x, code x ∈ U → b*pair x z = -1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, r < c → ∀ n : ℕ, 0 < n →
      ∀ w ∈ blBall m code r n, b*q w z ≤ 1-c := by
  obtain ⟨f,hf,ha,h₀⟩ := test_open hm hu hc hp
  refine ⟨_,half_pos ha,?_⟩
  intro r hr n hn w hw
  obtain ⟨u,hu,hh⟩ := hw
  have h := (abs_le.mp (hh f hf)).1
  have ht : (∑ i, f (code (w i))) + b*total (fun x => pair x z) w ≤ (n:ℝ) := by
    rw [total,mul_sum,← sum_add_distrib]
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp)
    by_cases hx : code (w i) ∈ U
    · rw [hz _ hx]
      linarith [(abs_le.mp (hf.1 (code (w i)))).2]
    rw [h₀ _ hx,zero_add]
    exact (le_abs_self _).trans_eq (by rw [abs_mul,hb,pair_abs,one_mul])
  rw [q,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<n)]
  simp only [Function.comp_apply] at h
  linarith [mul_le_mul_of_nonneg_left (hu.trans hr).le (Nat.cast_nonneg n)]

theorem ordered_gap (hβ : 0 < β) (hΓ : 0 < Γ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t < β) :
    ∃ c : ℝ, c ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ r : ℝ, r < c → ∀ n : ℕ, 0 < n →
      ∀ w ∈ blBall (bare β Γ) code r n, |q w (s,t)| ≤ 1-c := by
  have := bare_fin hβ.le hΓ.le
  have hm := bare_pos hβ.le hΓ.le
  obtain ⟨c,hc,h₁⟩ := time_gap hm (two_open s t)
    ⟨fun _ => 0,by simp [twoJumps]⟩ (two_mass hs hst ht hΓ) (s,t) 1 (by norm_num)
    (fun _ hw => by rw [one_mul,two_pair hw])
  let U := {y : ℕ → ℝ | y 1 < 1}
  have hu : IsOpen U := isOpen_lt (continuous_apply 1) continuous_const
  have hp : 0 < bare β Γ (code ⁻¹' U) := by
    have ha : 0 < bare β Γ {atom true} := by rw [static_wei hβ];positivity
    exact ha.trans_le (measure_mono (Set.singleton_subset_iff.mpr (by
      change code (atom true) 1 < 1; norm_num [code,atom])))
  obtain ⟨d,hd,h₂⟩ := time_gap hm hu ⟨fun _ => 1,show ¬ (1:ℝ)<1 from lt_irrefl _⟩ hp
    (s,t) (-1) (by norm_num) (by
      rintro ⟨b,k,x⟩ hx
      change (k:ℝ) < 1 at hx
      have hk : k < 1 := by exact_mod_cast hx
      have : k = 0 := by omega
      subst k
      cases b <;> norm_num [pair,pm,Paper3.value])
  refine ⟨min (min c d) (1/2),⟨by positivity,(min_le_right _ _).trans_lt (by norm_num)⟩,?_⟩
  intro r hr n hn w hw
  have h₃ : min (min c d) (1/2:ℝ) ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have h₄ : min (min c d) (1/2:ℝ) ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  exact abs_le.mpr ⟨by linarith [h₂ r (hr.trans_le h₄) n hn w hw],
    by linarith [h₁ r (hr.trans_le h₃) n hn w hw]⟩
end Paper3.Lap
