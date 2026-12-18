module

public import Paper3.ShapeMoment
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
def shapeValues (β Γ : ℝ) (p : ℕ) (r : ℝ) :=
  {v : ℝ | ∃ h, Density (shapeProb β Γ) h ∧
    (∫ x, moving x ∂changeLaw (shapeProb β Γ) h) < r ∧
    v = energyP p β (changeLaw (shapeProb β Γ) h) -
      (entropy (shapeProb β Γ) h - Real.log ((shapeLaw β Γ).real Set.univ))}

theorem shape_sup (hβ : 0 < β) (hΓ : 0 ≤ Γ) (p : ℕ) (hr : 0 < r) :
    sSup (shapeValues β Γ p r) =
      free β Γ + sSup (activityScores (shapeProb β Γ) p β r) := by
  have := shape_probability hβ.le hΓ
  have hm : 0 < (shapeProb β Γ).real {atom true} := by rw [static_prob hβ hΓ]; positivity
  have hx (v : ℝ) : v ∈ shapeValues β Γ p r ↔
      v-free β Γ ∈ activityScores (shapeProb β Γ) p β r := by
    simp only [shapeValues,activityScores,Set.mem_ofPred_eq,shape_mass hβ.le hΓ,free]
    constructor
    · rintro ⟨h,a,ha,rfl⟩; exact ⟨h,a,ha,by ring⟩
    rintro ⟨h,a,ha,hv⟩; exact ⟨h,a,ha,by linarith⟩
  have hu : ∀ v ∈ shapeValues β Γ p r,
      v ≤ free β Γ + sSup (activityScores (shapeProb β Γ) p β r) := by
    intro v hv
    linarith [le_csSup (activity_bound _ _ _ _) ((hx v).mp hv)]
  have hn := activity_base hm p β hr
  have hh (v : ℝ) (hv : v ∈ activityScores (shapeProb β Γ) p β r) :
      free β Γ + v ∈ shapeValues β Γ p r := (hx _).mpr (by simpa)
  apply le_antisymm
  · obtain ⟨v,hv⟩ := hn
    exact csSup_le ⟨_,hh v hv⟩ hu
  rw [← le_sub_iff_add_le']
  refine csSup_le hn ?_
  intro v hv
  linarith [le_csSup (show BddAbove (shapeValues β Γ p r) from ⟨_,fun v hv => hu v hv⟩) (hh v hv)]

theorem classical_laplace (hβ : 0 < β) (hΓ : 0 ≤ Γ) (p : ℕ) (hr : 0 < r) :
    Tendsto (fun n => Real.log (∫ g, piece β Γ g (mobile n r)ᶜ ∂disorder n p)/n)
      atTop (𝓝 (sSup (shapeValues β Γ p r))) := by
  have := shape_probability hβ.le hΓ
  have hm : 0 < (shapeProb β Γ).real {atom true} := by rw [static_prob hβ hΓ]; positivity
  rw [shape_sup hβ hΓ p hr]
  refine ((activity_limit hm p hβ.le hr).const_add (free β Γ)).congr' ?_
  filter_upwards [activity_pos hm p hβ.le hr,eventually_gt_atTop 0] with n hn hp
  rw [shape_moment hβ.le hΓ,Real.log_mul (pow_ne_zero _ (Real.cosh_pos _).ne') hn.ne',
    Real.log_pow,add_div,mul_div_cancel_left₀ _ (by positivity)]
  rfl
end Paper3.Lap
