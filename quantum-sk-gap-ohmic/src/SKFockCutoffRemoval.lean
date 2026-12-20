module

public import SKFockCutoffPassage
public import SKFockStieltjesStatic
public import ProperTransfer

@[expose] public section

namespace SKFock

open MeasureTheory Filter
open scoped Topology NNReal

/-- Cutoff passage including the exact static endpoint, given the physical
pointwise cutoff limits and the right continuity of the target at zero. -/
theorem cutoff_stieltjes_all_axis (σs : ℕ → FiniteMeasure ℝ) (B : ℝ≥0)
    (hB : ∀ n, (σs n).mass ≤ B) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x →
      Tendsto (fun n => ∫ w, w^2/(w^2+x) ∂(σs n : Measure ℝ)) atTop (𝓝 (f x)))
    (hlimInf : Tendsto f atTop (𝓝 0))
    (hstatic : Tendsto (fun n => f (zeroClock n)) atTop (𝓝 (f 0))) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧
      ∀ x, 0 ≤ x → (∫ w, w^2/(w^2+x) ∂σ) = f x := by
  obtain ⟨σ, hσ, hpos, hrep⟩ := cutoff_passage σs B hB f hf hlimInf
  have := hσ
  refine ⟨σ, hσ, hpos, fun x hx => ?_⟩
  exact (extend_stieltjes_at_zero σ hpos f (fun x hx => (hrep x hx).symm) hstatic x hx).symm

/-- Exact Transfer.Removal conclusion once the *physical* cutoff limits,
vanishing at infinity, and static right limit have been established. -/
theorem cutoff_removal_given_physical_limits (σs : ℕ → FiniteMeasure ℝ) (B : ℝ≥0)
    (hB : ∀ n, (σs n).mass ≤ B) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x →
      Tendsto (fun n => ∫ w, w^2/(w^2+x) ∂(σs n : Measure ℝ)) atTop (𝓝 (f x)))
    (hlimInf : Tendsto f atTop (𝓝 0))
    (hstatic : Tendsto (fun n => f (zeroClock n)) atTop (𝓝 (f 0)))
    (G K : ℝ → ℝ) (haxis : ∀ s, f (s^2) = Transfer.mc (Transfer.dm G) s /
      (1 + Transfer.mc (Transfer.dm K) s * Transfer.mc (Transfer.dm G) s)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ Transfer.Removal (fun _ : Unit => G) K (fun _ => σ) := by
  obtain ⟨σ, hσ, hpos, hrep⟩ := cutoff_stieltjes_all_axis σs B hB f hf hlimInf hstatic
  refine ⟨σ, hσ, fun _ => ⟨hpos, fun s => ?_⟩⟩
  exact (hrep (s^2) (sq_nonneg s)).trans (haxis s)

end SKFock

#print axioms SKFock.cutoff_stieltjes_all_axis
#print axioms SKFock.cutoff_removal_given_physical_limits
