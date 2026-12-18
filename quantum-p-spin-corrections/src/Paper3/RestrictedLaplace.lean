module

public import Paper3.NormalizeLaw
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {m : Measure Loop} [IsFiniteMeasure m] {r : ℝ}

def values (m : Measure Loop) (p : ℕ) (β δ : ℝ) :=
  {v : ℝ | ∃ h : Loop → ℝ,
    Measurable h ∧ (∀ w, 0 ≤ h w) ∧ Integrable h m ∧ avg m h = 1 ∧
    Integrable (fun w => h w * Real.log (h w)) m ∧
    (∃ r : ℝ, r < δ ∧ ∀ f : (ℕ → ℝ) → ℝ, Test f →
      |avg m (fun w => h w * f (code w)) - avg m (f ∘ code)| ≤ r) ∧
    v = (∫ z, (avg m (fun w => h w * Thermo.pair w z))^p ∂Thermo.area β)/4 -
      avg m (fun w => h w * Real.log (h w))}

theorem score_eq (hm : 0 < m.real Set.univ) (p : ℕ) (β δ : ℝ) :
    scores (unitLaw m) p β δ = values m p β δ := by
  have := unit_prob hm
  have he (h : Loop → ℝ) (a : Density (unitLaw m) h) :
      Fits (unitLaw m) (changeLaw (unitLaw m) h) δ ↔
      ∃ r : ℝ, r < δ ∧ ∀ f : (ℕ → ℝ) → ℝ, Test f →
        |avg m (fun w => h w * f (code w)) - avg m (f ∘ code)| ≤ r := by
    have := a.prob
    simp only [Fits,avg,probReal_univ,div_one,a.change,unit_avg,Function.comp_apply]
  have hv (h : Loop → ℝ) (a : Density (unitLaw m) h) :
      energyP p β (changeLaw (unitLaw m) h) - entropy (unitLaw m) h =
      (∫ z, (avg m (fun w => h w * Thermo.pair w z))^p ∂Thermo.area β)/4 -
      avg m (fun w => h w * Real.log (h w)) := by
    simp only [energyP,corr,entropy,a.change,unit_avg]
  ext v
  constructor
  · rintro ⟨h,a,hf,rfl⟩
    exact ⟨h,a.meas,a.nn,(unit_int hm _).mp a.int,(unit_avg m h).symm.trans a.mass,
      (unit_int hm _).mp a.fin,(he h a).mp hf,hv h a⟩
  rintro ⟨h,h₁,h₂,_,h₄,h₅,h₆,rfl⟩
  have a : Density (unitLaw m) h :=
    ⟨h₁,h₂,(unit_avg m h).trans h₄,(unit_int hm _).mpr h₅⟩
  exact ⟨h,a,(he h a).mpr h₆,(hv h a).symm⟩

theorem restricted_laplace (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (hr : 0 < r) :
    Tendsto (fun n => Real.log (∫ g, piece β Γ g (blBall (bare β Γ) code r n)
      ∂disorder n p)/n) atTop (𝓝 (free β Γ + sSup (values (bare β Γ) p β r))) := by
  have := bare_fin hβ hΓ
  have hm := bare_pos hβ hΓ
  have := unit_prob hm
  have ht := (laplace_prob (unitLaw (bare β Γ)) p hβ hr).const_add (free β Γ)
  rw [best,score_eq hm] at ht
  refine ht.congr' ?_
  filter_upwards [region_pos (unitLaw (bare β Γ)) p hβ hr,eventually_gt_atTop 0] with n hn hp
  rw [normalized_moment hβ hΓ,Real.log_mul (pow_ne_zero _ (Real.cosh_pos _).ne') hn.ne',
    Real.log_pow,add_div,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem laplace (β Γ : ℝ) (hβ : 0 < β) (hΓ : 0 < Γ) (p : ℕ) (_hp : 2 ≤ p)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => Real.log (∫ g, piece β Γ g (blBall (bare β Γ) code δ n)
      ∂disorder n p)/n) atTop (𝓝 (free β Γ + sSup (values (bare β Γ) p β δ))) :=
  restricted_laplace hβ.le hΓ.le p hδ
end Paper3.Lap
