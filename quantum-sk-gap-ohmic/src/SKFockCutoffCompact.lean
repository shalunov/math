module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Tactic

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

abbrev CutInterval := Set.Icc (0 : ℝ) 1

noncomputable def cutoffTest (x : ℝ) (q : CutInterval) : ℝ :=
  (q : ℝ) / ((q : ℝ) + x * (1-(q : ℝ)))

theorem cutoff_den_pos {x : ℝ} (hx : 0 < x) (q : CutInterval) :
    0 < ((q : ℝ) + x * (1-(q : ℝ))) := by
  by_cases h : (q : ℝ) = 0
  · simpa [h] using hx
  · have hp := lt_of_le_of_ne q.property.1 (Ne.symm h)
    have hh := mul_nonneg hx.le (sub_nonneg.mpr q.property.2)
    linarith

theorem cutoffTest_continuous (x : ℝ) (hx : 0 < x) : Continuous (cutoffTest x) := by
  exact continuous_subtype_val.div
    (continuous_subtype_val.add (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
    (fun q => (cutoff_den_pos hx q).ne')

/-- A single compact weak cluster measure realizes every positive-axis test
when these tests have known limits. No rate or simultaneous diagonal
selection over test arguments is needed. -/
theorem cutoff_compactified_tests (ν : ℕ → FiniteMeasure CutInterval) (B : ℝ≥0)
    (hB : ∀ n, (ν n).mass ≤ B) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x →
      Tendsto (fun n => ∫ q, cutoffTest x q ∂(ν n : Measure CutInterval)) atTop (𝓝 (f x))) :
    ∃ μ : FiniteMeasure CutInterval, μ.mass ≤ B ∧
      ∀ x, 0 < x → (∫ q, cutoffTest x q ∂(μ : Measure CutInterval)) = f x := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace CutInterval B
  have hto : Tendsto ν atTop (𝓟 {m : FiniteMeasure CutInterval | m.mass ≤ B}) :=
    tendsto_principal.mpr (Eventually.of_forall hB)
  obtain ⟨μ, hμ, hcl⟩ := hc hto
  refine ⟨μ, hμ, ?_⟩
  intro x hx
  let g : CutInterval →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨cutoffTest x, cutoffTest_continuous x hx⟩
  let F (m : FiniteMeasure CutInterval) : ℝ := ∫ q, g q ∂(m : Measure CutInterval)
  have hcont : ContinuousAt F μ :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id g
  have hmc : MapClusterPt (F μ) atTop (F ∘ ν) := (show MapClusterPt μ atTop ν from hcl).continuousAt_comp hcont
  have hlim : Tendsto (F ∘ ν) atTop (𝓝 (f x)) := hf x hx
  let G := 𝓝 (F μ) ⊓ map (F ∘ ν) atTop
  have : NeBot G := hmc
  change F μ = f x
  exact tendsto_nhds_unique (f := id) (l := G)
    (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left (inf_le_right.trans hlim))

end SKFock

#print axioms SKFock.cutoff_compactified_tests
