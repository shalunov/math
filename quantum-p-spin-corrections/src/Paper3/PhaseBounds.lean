module

public import Paper3.ActiveSites
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ η s b : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem quantum_margin (hβ : 0 < β) (h : rem β < free β Γ) :
    ∃ s : ℝ, 0 < s ∧ rem β+β*s < free β Γ := by
  refine ⟨(free β Γ-rem β)/β/2,by have := sub_pos.mpr h; positivity,?_⟩
  rw [← mul_div_assoc,mul_div_cancel₀ _ hβ.ne']
  linarith

theorem classical_margin (h : free β Γ < rem β) :
    ∃ s : ℝ, 0 < s ∧ free β (Γ*Real.exp s) < rem β := by
  have hc : Continuous (fun s => free β (Γ*Real.exp s)) := by
    unfold free
    exact Continuous.log (by fun_prop) fun _ => (Real.cosh_pos _).ne'
  have he := (hc.tendsto 0).eventually_lt_const
    (show free β (Γ*Real.exp 0) < rem β by simpa using h)
  obtain ⟨s,hs,hh⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  exact ⟨s,hh,hs⟩

theorem quantum_residence (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hs : 0 < s)
    (h : rem β+β*s < free β Γ) (he : 0 < η) (ht : 0 < t) (hu : β*t < s*η/4) :
    ∀ᶠ p : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {g : (n : ℕ) → Ω → Couplings n p}, (∀ n, MeasurePreserving (g n) μ (disorder n p)) →
      ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
        mass β Γ (g n z) (prolonged β t η (g n z)) ≤ Real.exp (-(n*(s*η/2))) := by
  obtain ⟨k,D,_,hv⟩ := parameters ht
  have hδ : 0 < s*η/12 := by positivity
  filter_upwards [hv,(loss_zero β Γ k D).eventually_le_const hδ] with p hp hl
  intro Ω _ μ _ g hg
  filter_upwards [hp.estimate hβ hΓ hg,free_ae hβ hΓ hg] with z hz hf
  filter_upwards [eventually_gt_atTop 0,hz s _ hδ,hf _ hδ] with n hn h₁ h₂
  have h₃ : ceiling β Γ t s (rem β) ≤ free β Γ+s*η/4 := by
    exact max_le (by linarith) (by linarith)
  refine (residence_bound hβ.le hΓ hs.le t η (g n z)).trans ?_
  rw [ratio_exact hn (show 0 < Zs β Γ t s (g n z) from partition_pos _ _ _)
    (Z_pos _ _ _) _,Real.exp_le_exp,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change value β Γ t s (g n z)-sample β Γ (g n z)-s*η ≤ _
  linarith

theorem classical_activity (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hs : 0 < s)
    (h : free β Γ < rem β) (h' : free β (Γ*Real.exp s) < rem β) (hb : 0 < b) :
    ∀ᶠ p : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {g : (n : ℕ) → Ω → Couplings n p}, (∀ n, MeasurePreserving (g n) μ (disorder n p)) →
      ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
        mass β Γ (g n z) (mobile n b) ≤ Real.exp (-(n*(s*b))) := by
  let G := Γ*Real.exp s
  have hG : 0 ≤ G := by unfold G; positivity
  have hl := (leading hβ hΓ).1
  have hh := (leading hβ hG).2
  rw [max_eq_left h.le] at hl
  rw [max_eq_left (show free β G ≤ rem β from h'.le)] at hh
  have hδ : 0 < s*b/4 := by positivity
  filter_upwards [hl.eventually_const_lt (show rem β-s*b/4 < rem β by linarith),
    hh.eventually_lt_const (show rem β < rem β+s*b/4 by linarith)] with p hp₁ hp₂
  intro Ω _ μ _ g hg
  filter_upwards [quenched_centering hβ hΓ hg,quenched_centering hβ hG hg] with z hz hz'
  filter_upwards [eventually_gt_atTop 0,
    eventually_lt_of_lt_liminf hp₁ (Thermo.pressure_bounds p hβ.le hΓ).2,
    eventually_lt_of_limsup_lt hp₂ (Thermo.pressure_bounds p hβ.le hG).1,
    hz.eventually_const_le (neg_neg_of_pos hδ),hz'.eventually_le_const hδ]
    with n hn hl₁ hu₁ hl₂ hu₂
  refine (activity_bound (g n z) hβ.le hΓ hs.le b).trans ?_
  rw [ratio_exact hn (Z_pos _ _ _) (Z_pos _ _ _) _,Real.exp_le_exp,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold G at *
  linarith
end Paper3.Cut
