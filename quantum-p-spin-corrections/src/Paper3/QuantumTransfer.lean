module

public import Paper3.LowResidence
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ I : ℝ}

theorem transfer (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : rem β < free β Γ)
    (hI : 0 < I) {E : (n : ℕ) → Set (Paths n)} (hm : ∀ n, MeasurableSet (E n))
    (hf : ∀ᶠ n : ℕ in atTop, (bareN n β Γ).real (E n) ≤ Real.exp (n*(free β Γ-I))) :
    ∀ᶠ p in atTop, Kept β Γ p E := by
  obtain ⟨s,hs,hh⟩ := quantum_margin hβ h
  let u := a+1
  have hu : 0 < u := add_pos a_pos one_pos
  let η := I/8/u
  have he : 0 < η := by unfold η; positivity
  have heu : u*η ≤ I/4 := by rw [show η=I/8/u from rfl,mul_div_cancel₀ _ hu.ne'];linarith
  let t := min I (s*η)/8/β
  have ht : 0 < t := by unfold t; positivity
  have het : β*t = min I (s*η)/8 := mul_div_cancel₀ _ hβ.ne'
  have ht₁ : β*t ≤ I/4 := by linarith [min_le_left I (s*η)]
  have ht₂ : β*t < s*η/4 := by linarith [min_le_right I (s*η),mul_pos hs he]
  have ha : 0 < s*η/2 := by positivity
  have hb : 0 < I/4 := by positivity
  filter_upwards [quantum_residence hβ hΓ hs hh he ht ht₂,High.ready] with p hp hr
  have hc := half_pos (lt_min ha hb)
  refine ⟨_,hc,?_⟩
  intro Ω _ μ _ g hg
  filter_upwards [hp hg,free_ae hβ hΓ hg,hr.almost_sure hg] with z hz hl hu'
  have bound : ∀ᶠ n : ℕ in atTop, mass β Γ (g n z) (E n) ≤
      Real.exp (-(n*(min (s*η/2) (I/4)/2))) := by
    filter_upwards [eventually_gt_atTop 0,hz,hl _ hb,hu'.1.2.2 1 one_pos,hf,combine ha hb]
      with n hn hm₁ hl₁ hu₁ hf₁ hs₁
    have hv : High.peak (g n z) ≤ n*u := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp hu₁.2
    exact (low_mass _ hβ.le hΓ ht.le hu.le hv ht₁ heu hn hl₁ (hm n) hf₁).trans
      ((add_le_add_left hm₁ _).trans hs₁)
  obtain ⟨hpos,hlim⟩ := preserve hβ.le hΓ hc (g:=fun n => g n z) hm bound
  exact ⟨bound.and hpos,hlim⟩
end Paper3.Cut
