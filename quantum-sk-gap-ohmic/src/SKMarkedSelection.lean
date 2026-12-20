module
public import SKBoxIncrement

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem increment_frequent {A B : ℕ → ℝ} {F : ℝ}
    (u : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 F))
    (v : Tendsto (fun n => B n - (A (n+1)-A n)) atTop (𝓝 0))
    {ε : ℝ} (e : 0 < ε) : ∃ᶠ n in atTop, B n < F+ε := by
  by_contra h
  have b := not_frequently.mp h
  obtain ⟨N,j⟩ := eventually_atTop.1 (b.and (v.eventually (gt_mem_nhds (half_pos e))))
  let c := F+ε/2
  let d := A N - N*c
  have q (n : ℕ) (p : N ≤ n) : d + n*c ≤ A n := by
    induction n, p using Nat.le_induction with
    | base => simp [d]
    | succ n hn ih =>
      obtain ⟨x,y⟩ := j n hn
      rw [Nat.cast_succ,add_mul,one_mul]
      have r : c ≤ A (n+1) - A n := by unfold c;linarith [le_of_not_gt x]
      linarith
  have t : Tendsto (fun n : ℕ => d / n + c) atTop (𝓝 c) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat d).add_const c
  have z : c ≤ F := le_of_tendsto_of_tendsto t u (by
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n p hn
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0),mul_comm c]
    exact q n p)
  unfold c at z
  linarith

theorem gain_frequent (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) {ε : ℝ} (e : 0 < ε) :
    ∃ᶠ n in atTop, boxGain Γ β γ X n < physicalF Γ β X + ε :=
  increment_frequent (box_total_limit hg hb h.2 X) (gain_telescope hg hb h X) e

theorem sk_marked_selection : ∀ {Γ β γ : ℝ}, 0 ≤ Γ → 0 < β → γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
  ∀ X : Kern,
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (1:ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc];norm_num⟩
  let da := Measure.infinitePi (fun _ : ℕ => volume.restrict (Set.Icc (1:ℝ) 2))
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      (∫ a, (∫ h, fixedGain Γ β X (commonTilt β γ a h) ∂powerLaw n) ∂da) <
      physicalF Γ β X + ε := by
  intro Γ β γ hg hb h X
  exact fun ε e => gain_frequent hg hb h X e

theorem good_parameter (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (X : Kern) {b : ℝ} (u : boxGain Γ β γ X n < b) :
    ∃ a, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ tensorGain n Γ β γ X a < b := by
  by_contra! q
  have w := integral_mono_ae (integrable_const b) (tensor_box_int hg hb hn h X)
    (box_support.mono fun a ha => q a ha)
  rw [integral_const,probReal_univ,one_smul] at w
  exact u.not_ge w

-- REPORTS
end SK
end
end
#check SK.increment_frequent
#print axioms SK.increment_frequent
#check SK.gain_frequent
#print axioms SK.gain_frequent
#check SK.sk_marked_selection
#print axioms SK.sk_marked_selection
#check SK.good_parameter
#print axioms SK.good_parameter
