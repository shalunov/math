module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace SKFock

open Filter
open scoped Topology

/-- Remove a source-side bounded clipping by taking the physical cold
limit first, then clip radius →∞. This needs only a uniform physical
Gaussian cubic tail; it does not assume existence or convergence of a
thermal trace with the unclipped unbounded insertion. -/
theorem original_cubic_clip_cold_transfer
    (physical : ℝ→ℝ) (clipped : ℝ→ℝ→ℝ) (ground : ℝ→ℝ)
    {L C : ℝ} (hGround : Tendsto ground atTop (𝓝 L))
    (hClip : ∀ R : ℝ,0<R→Tendsto (clipped R) atTop (𝓝 (ground R)))
    (hErr : ∀ R : ℝ,0<R→∀ᶠ β in atTop,|physical β-clipped R β|≤C/R) :
    Tendsto physical atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0<ε/3 := by positivity
  obtain ⟨R,hR,hG⟩ := ((eventually_gt_atTop (max (0:ℝ) (3*C/ε))).and
      ((Metric.tendsto_nhds.mp hGround) (ε/3) he)).exists
  have hR₀ : 0<R := lt_of_le_of_lt (le_max_left ..) hR
  have hCR : C/R<ε/3 := by
    apply (div_lt_iff₀ hR₀).mpr
    have h := lt_of_le_of_lt (le_max_right 0 (3*C/ε)) hR
    have h' := (div_lt_iff₀ hε).mp h
    linarith
  rw [Real.dist_eq] at hG
  filter_upwards [hErr R hR₀,(Metric.tendsto_nhds.mp (hClip R hR₀)) (ε/3) he]
    with β hE hF
  rw [Real.dist_eq] at hF ⊢
  calc
    _ ≤ |physical β-clipped R β|+|clipped R β-L| := abs_sub_le _ _ _
    _ ≤ |physical β-clipped R β|+(|clipped R β-ground R|+|ground R-L|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ < _ := by linarith

end SKFock

#print axioms SKFock.original_cubic_clip_cold_transfer
