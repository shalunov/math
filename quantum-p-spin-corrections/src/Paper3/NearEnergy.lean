module

public import Paper3.QuantumValue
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
theorem empirical (a : Fits μ ν r) (p : ℕ) (β : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ w ∈ blBall μ code r n,
      |actionCov p β w w / 2 - n*energyP p β ν| ≤ n*ε := by
  obtain ⟨n,hb,hg,hn⟩ := ((near_ball a (show (1:ℝ)/2 < 1 by norm_num)).and
    ((grid_typical ν p β he (show (1:ℝ)/2 < 1 by norm_num)).and
      (eventually_gt_atTop 0))).exists
  obtain ⟨E,hm,hp,hg⟩ := hg
  have hx : (blBall μ code r n ∩ E).Nonempty := by
    by_contra hh
    have ht := measureReal_union_le (μ:=law ν n) (blBall μ code r n)ᶜ Eᶜ
    rw [← Set.compl_inter,Set.not_nonempty_iff_eq_empty.mp hh,Set.compl_empty,
      measureReal_compl (bl_meas μ code_meas r n),measureReal_compl hm,probReal_univ] at ht
    linarith
  obtain ⟨w,hw,h⟩ := hx
  exact ⟨n,hn,w,hw,hg w h⟩

theorem energy_nn (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β) :
    0 ≤ energyP p β μ := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn,w,_,hw⟩ := empirical (μ:=μ) (ν:=μ) (r:=1)
    ⟨0,zero_lt_one,fun _ _ => by simp⟩ p β he
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  linarith [(abs_le.mp hw).2,(cov_bounds p hβ w).1]

theorem energy_small (hβ : 0 < β) (hΓ : 0 < Γ) {b : ℕ → ℝ}
    (hb : Shrinks b) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∀ ν : Measure Loop, IsProbabilityMeasure ν →
      Fits (unitLaw (bare β Γ)) ν (b p) → energyP p β ν < ε := by
  have := bare_fin hβ.le hΓ.le
  have hm := bare_pos hβ.le hΓ.le
  have := unit_prob hm
  filter_upwards [uniform_self hβ hΓ hb.2.1 he] with p hp
  intro ν hν ha
  obtain ⟨n,hn,w,hw,hg⟩ := empirical ha p β (half_pos he)
  rw [unit_ball hm] at hw
  have ht := hp n hn w hw
  simp_rw [← abs_pow] at ht
  have hu : (∫ z, q w z ^ p ∂area β) < ε :=
    ((le_abs_self _).trans abs_integral_le_integral_abs).trans_lt ht
  rw [cov_integral] at hg
  have hpos : (0:ℝ)<n := by positivity
  apply lt_of_mul_lt_mul_left _ hpos.le
  linarith [(abs_le.mp hg).1,mul_lt_mul_of_pos_left hu hpos,mul_pos hpos he]

theorem near_entropy (hβ : 0 < β) (hΓ : 0 < Γ) {b : ℕ → ℝ} (hb : Shrinks b)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {H : ℕ → Loop → ℝ}
    (hh : ∀ᶠ p in atTop, let m := unitLaw (bare β Γ)
          Density m (H p) ∧ Fits m (changeLaw m (H p)) (b p) ∧
          best m p β (b p) ≤ energyP p β (changeLaw m (H p)) - entropy m (H p) + e p) :
    Tendsto (fun p => entropy (unitLaw (bare β Γ)) (H p)) atTop (𝓝 0) := by
  have := bare_fin hβ.le hΓ.le
  have := unit_prob (bare_pos hβ.le hΓ.le)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hh.mono fun _ h => ha.trans_le h.1.nonneg
  intro a ha
  filter_upwards [hh,energy_small hβ hΓ hb (half_pos ha),
    he.eventually_lt_const (half_pos ha)] with p hp hg ht
  have hs := le_csSup (score_bound (unitLaw (bare β Γ)) p β (b p))
    (baseline _ _ _ (hb.2.2 p).1)
  have hn := (energy_nn (unitLaw (bare β Γ)) p hβ.le).trans hs
  have hi := hn.trans hp.2.2
  have hu := hg _ hp.1.prob hp.2.1
  linarith only [hi,hu,ht]
end Paper3.Lap
