module

public import Paper3.LapUpper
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

omit [IsProbabilityMeasure μ] in
theorem near_ball (a : Fits μ ν r) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, s < (law ν n).real (blBall μ code r n) := by
  obtain ⟨u,hu,hf⟩ := a
  have ht := typical_ball (μ:=ν) (by simp) code_meas (sub_pos.mpr hu)
  simp only [probReal_univ,one_pow,div_one] at ht
  filter_upwards [ht.eventually_const_lt hs] with n hn
  refine hn.trans_le (measureReal_mono ?_ (measure_ne_top _ _))
  intro w hw
  obtain ⟨v,hv,hg⟩ := hw
  refine ⟨v+u,by linarith,?_⟩
  intro f h
  refine (abs_sub_le _ (n*avg ν (f ∘ code)) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),mul_add]
  exact add_le_add (hg f h) (mul_le_mul_of_nonneg_left (hf f h) (Nat.cast_nonneg _))

theorem tests_typical (ν : Measure Loop) [IsProbabilityMeasure ν]
    {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Loop → ℝ} (hf : ∀ i, B (F i))
    (hδ : 0 < δ) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, ∃ E : Set (Paths n), MeasurableSet E ∧ s < (law ν n).real E ∧
      ∀ w ∈ E, ∀ i, sampleAvg (F i) w ≤ avg ν (F i)+δ := by
  let E (n : ℕ) := {w : Paths n | ∀ i, sampleAvg (F i) w ≤ avg ν (F i)+δ}
  have hm (n : ℕ) : MeasurableSet (E n) := by
    unfold E
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((total_B (hf i) n).meas.div_const n) measurable_const
  obtain ⟨I,hI,hb⟩ := finite_tests (μ:=ν) (by simp) hf hδ (E:=fun n => (E n)ᶜ) (by
    intro n _ w hw
    change ¬ ∀ i, sampleAvg (F i) w ≤ avg ν (F i)+δ at hw
    obtain ⟨i,hi⟩ := not_forall.mp hw
    exact ⟨i,le_of_not_ge hi⟩)
  filter_upwards [hb,(Cut.decay hI).eventually_lt_const (sub_pos.mpr hs)] with n hn ht
  refine ⟨E n,hm n,?_,fun _ hw => hw⟩
  rw [measureReal_compl (hm n),probReal_univ,probReal_univ,Real.log_one,zero_sub,mul_neg] at hn
  linarith

theorem grid_typical (ν : Measure Loop) [IsProbabilityMeasure ν] (p : ℕ) (β : ℝ)
    (hε : 0 < ε) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, ∃ E : Set (Paths n), MeasurableSet E ∧ s < (law ν n).real E ∧
      ∀ w ∈ E, |actionCov p β w w/2-n*energyP p β ν| ≤ n*ε := by
  obtain ⟨δ,hd,he⟩ := accuracy β p hε
  obtain ⟨k,hk⟩ := ((mean_zero ν β).eventually_le_const (half_pos hd)).exists
  let F : Option (Mesh k × Bool) → Loop → ℝ
    | none => Thermo.loss β k
    | some (j,true) => fun x => pair x (locate k j)
    | some (j,false) => fun x => -1 * pair x (locate k j)
  have hf : ∀ i, B (F i) := by
    rintro (_|⟨j,(_|_)⟩)
    · exact site_B _ (err_joint _)
    · exact (pair_site _).cm _
    exact pair_site _
  filter_upwards [eventually_gt_atTop 0,tests_typical ν hf (half_pos hd) hs] with n hn hh
  obtain ⟨E,hm,hp,hg⟩ := hh
  refine ⟨E,hm,hp,?_⟩
  intro w hw
  refine (grid_estimate ν p hn w (k:=k) ?_ ?_ (hk.trans (half_le_self hd.le))).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))
  · intro j
    have hp' := hg w hw (some (j,true))
    have hm' := hg w hw (some (j,false))
    simp only [F,sampleAvg,avg,probReal_univ,div_one,total,sum_neg_distrib,
      integral_neg,neg_one_mul,neg_div] at hp' hm'
    unfold q total corr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl := hg w hw none
  simp only [F,sampleAvg,avg,probReal_univ,div_one] at hl
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp (hl.trans (by linarith))
end Paper3.Lap
