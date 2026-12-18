module

public import Paper3.ActivityLimit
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
def shapeLaw (β Γ : ℝ) := (bare β Γ).map (shape β)
def shapeProb (β Γ : ℝ) := unitLaw (shapeLaw β Γ)

theorem shape_mass (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    (shapeLaw β Γ).real Set.univ = Real.cosh (β*Γ) := by
  rw [shapeLaw,Measure.real_def,Measure.map_apply (shape_meas β) MeasurableSet.univ,
    Set.preimage_univ]
  exact bare_real hβ hΓ

theorem shape_finite (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) : IsFiniteMeasure (shapeLaw β Γ) := by
  have := bare_fin hβ hΓ
  unfold shapeLaw
  infer_instance

theorem shape_probability (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) : IsProbabilityMeasure (shapeProb β Γ) := by
  have := shape_finite hβ hΓ
  exact unit_prob ((shape_mass hβ hΓ).symm ▸ Real.cosh_pos _)

theorem static_prob (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    (shapeProb β Γ).real {atom true} = (Real.cosh (β*Γ))⁻¹ := by
  rw [shapeProb,unitLaw,Measure.real_def,Measure.smul_apply,shape_mass hβ.le hΓ,
    shapeLaw,shape_atom hβ,smul_eq_mul,mul_one,ENNReal.toReal_ofReal (by positivity)]

theorem flip_value (w : Loop) (s : ℝ) :
    pm (Paper3.value (reflect w) s) = -pm (Paper3.value w s) := by
  have h (b c : Bool) : pm (xor (!b) c) = -pm (xor b c) := by
    cases b <;> cases c <;> norm_num [pm]
  exact h w.1 (decide ((∑ j ∈ range (2*w.2.1), if w.2.2 j ≤ s then 1 else 0 : ℕ) % 2 = 1))

theorem pair_shape (β : ℝ) (w : Loop) (z : Time) : pair (shape β w) z = pair w z := by
  unfold shape
  split
  · rfl
  rw [pair,flip_value,flip_value,neg_mul_neg,pair]

theorem weight_shape (p : ℕ) (β : ℝ) (w : Paths n) :
    weight p β (shape β ∘ w) = weight p β w := by
  simp only [weight,cov_integral,q,total,Function.comp_apply,pair_shape]

theorem active_shape (β : ℝ) (w : Paths n) : active (shape β ∘ w) = active w := by
  have hh (v : Loop) : (shape β v).2.1 = v.2.1 := by unfold shape;split <;> rfl
  simp only [active,Function.comp_apply,hh]

theorem push_moment (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p n : ℕ) (r : ℝ) :
    integralZ (bare β Γ) p β (mobile n r)ᶜ = integralZ (shapeLaw β Γ) p β (mobile n r)ᶜ := by
  have := bare_fin hβ hΓ
  let T := fun w : Paths n => shape β ∘ w
  have hm : Measurable T := measurable_pi_lambda _ fun i => (shape_meas β).comp (measurable_pi_apply i)
  have he : (law (bare β Γ) n).map T = law (shapeLaw β Γ) n :=
    Measure.pi_map_pi (μ:=fun _ : Fin n => bare β Γ) (f:=fun _ => shape β)
      (fun _ => (shape_meas β).aemeasurable)
  have hp : T ⁻¹' (mobile n r)ᶜ = (mobile n r)ᶜ := by
    ext w; simp only [T,Set.mem_preimage,Set.mem_compl_iff,mobile,Set.mem_ofPred_eq,active_shape]
  rw [integralZ,integralZ,← he,setIntegral_map (mobile_meas n r).compl
    (weight_B n p hβ).meas.aestronglyMeasurable hm.aemeasurable,hp]
  simp only [T,weight_shape]

theorem shape_moment (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p n : ℕ) (r : ℝ) :
    (∫ g, piece β Γ g (mobile n r)ᶜ ∂disorder n p) =
    Real.cosh (β*Γ)^n * calm (shapeProb β Γ) p β r n := by
  have := shape_finite hβ hΓ
  have hp : 0 < (shapeLaw β Γ).real Set.univ := by rw [shape_mass hβ hΓ];exact Real.cosh_pos _
  rw [bare_moment hβ hΓ,push_moment hβ hΓ,calm,shapeProb,integralZ,integralZ,unit_pi hp,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_pow,shape_mass hβ hΓ,
    ENNReal.toReal_ofReal (inv_pos.mpr (Real.cosh_pos _)).le,smul_eq_mul,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Real.cosh_pos _).ne')]
end Paper3.Lap
