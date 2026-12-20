module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation is continuous when the operators converge strongly on fixed
vectors and are uniformly bounded near the clock. Norm convergence of the
operator family, which fails for an unbounded generator at zero, is not used. -/
theorem strong_eval_tendsto {T : Type*} {l : Filter T} {A : T→E→L[ℝ] F} {B : E→L[ℝ] F}
    {f : T→E} {x : E} {C : ℝ} (hC : ∀ᶠ t in l, ‖A t‖ ≤ C)
    (hA : ∀ y, Tendsto (fun t => A t y) l (𝓝 (B y)))
    (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun t => A t (f t)) l (𝓝 (B x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht₁ := tendsto_iff_norm_sub_tendsto_zero.mp hf
  have ht₂ := tendsto_iff_norm_sub_tendsto_zero.mp (hA x)
  have hlim : Tendsto (fun t => C*‖f t-x‖+‖A t x-B x‖) l (𝓝 0) := by
    simpa using (ht₁.const_mul C).add ht₂
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hC] with t ht
  calc
    ‖A t (f t) - B x‖ = ‖A t (f t-x) + (A t x-B x)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖A t (f t-x)‖+‖A t x-B x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (((A t).le_opNorm (f t-x)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) le_rfl

/-- Strong operator product rule, using a derivative only on the current
fixed vector, not differentiability into operator norm. -/
theorem hasDerivAt_strong_eval {A : ℝ→E→L[ℝ] F} {f : ℝ→E}
    {t : ℝ} {f' : E} {g' : F} {C : ℝ} (hC : ∀ᶠ s in 𝓝[≠] t, ‖A s‖ ≤ C)
    (hA : ∀ y, Tendsto (fun s => A s y) (𝓝[≠] t) (𝓝 (A t y)))
    (hf : HasDerivAt f f' t)
    (hfixed : HasDerivAt (fun s => A s (f t)) g' t) :
    HasDerivAt (fun s => A s (f s)) (A t f'+g') t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h₁ := strong_eval_tendsto hC hA hf.tendsto_slope
  have h₂ := hfixed.tendsto_slope
  exact (h₁.add h₂).congr' (.of_forall fun s => by
    simp only [slope_def_module,map_smul,map_sub,smul_sub]
    abel)

/-- Local interaction-picture derivative for a bounded flip B, when the two
actual heat orbits have their declared common-domain generator derivatives.
There is no norm derivative of the unbounded heat semigroup in this proof. -/
theorem interaction_picture_derivative
    {U V : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {x H₀V : E} {β t C : ℝ}
    (hC : ∀ᶠ s in 𝓝[≠] t, ‖U (β-s)‖ ≤ C)
    (hU : ∀ y, Tendsto (fun s => U (β-s) y) (𝓝[≠] t) (𝓝 (U (β-t) y)))
    (hV : HasDerivAt (fun s => V s x) (-(H₀V+B (V t x))) t)
    (hfixed : HasDerivAt (fun s => U (β-s) (V t x)) (U (β-t) H₀V) t) :
    HasDerivAt (fun s => U (β-s) (V s x)) (-(U (β-t) (B (V t x)))) t := by
  have h := hasDerivAt_strong_eval hC hU hV hfixed
  refine h.congr_deriv ?_
  rw [map_neg,map_add]
  abel

variable [CompleteSpace E]

/-- The exact one-time bounded perturbation Duhamel identity from the
interaction derivative. Endpoint continuity and true integrability are
explicit hypotheses, ready for the original spectral heat orbits. -/
theorem duhamel_from_interaction {U V : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E}
    {x : E} {β : ℝ} (hβ : 0≤β)
    (hU0 : ∀ y, U 0 y=y) (hV0 : V 0 x=x)
    (hc : ContinuousOn (fun s => U (β-s) (V s x)) (Icc 0 β))
    (hd : ∀ s ∈ Ioo 0 β,
      HasDerivAt (fun r => U (β-r) (V r x)) (-(U (β-s) (B (V s x)))) s)
    (hi : IntervalIntegrable (fun s => U (β-s) (B (V s x))) volume 0 β) :
    V β x = U β x - ∫ s in 0..β, U (β-s) (B (V s x)) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβ hc hd hi.neg
  rw [intervalIntegral.integral_neg,sub_self,sub_zero,hU0,hV0] at he
  calc
    V β x = (V β x - U β x) + U β x := by abel
    _ = -(∫ s in 0..β, U (β-s) (B (V s x))) + U β x := by rw [←he]
    _ = _ := by abel

#print axioms hasDerivAt_strong_eval
#print axioms interaction_picture_derivative
#print axioms duhamel_from_interaction

end SK.PhysicalRenewal.Mehl
