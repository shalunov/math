module
public import IU1183Segment
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

/-- The entire family of clipped multiples has small oscillation near
a positive mesh value. Beyond one finite index the family is constant. -/
theorem clipped {X : Type u} [TopologicalSpace X] {d : X → ℝ} {z : X}
    (pd : 0 < d z) (cd : ContinuousAt d z) :
    ∀ᶠ x in 𝓝 z, d x < 2*d z ∧
      ∀ k : ℕ, |min ((k:ℝ)*d z) 1 - min ((k:ℝ)*d x) 1| < d z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / d z)
  have a : 1 < (N:ℝ)*d z := (div_lt_iff₀ pd).mp hN
  have bd : ∀ᶠ x in 𝓝 z, d x < 2*d z :=
    cd.eventually (gt_mem_nhds (show d z < 2*d z by linarith))
  have gt : ∀ᶠ x in 𝓝 z, 1 < (N:ℝ)*d x :=
    (continuousAt_const.mul cd).eventually (lt_mem_nhds a)
  have fin : ∀ᶠ x in 𝓝 z, ∀ k ∈ Finset.range N,
      |min ((k:ℝ)*d z) 1 - min ((k:ℝ)*d x) 1| < d z := by
    apply (eventually_all_finset _).mpr
    intro k _
    have c : ContinuousAt (fun x => min ((k:ℝ)*d x) 1) z :=
      (continuousAt_const.mul cd).min continuousAt_const
    filter_upwards [Metric.tendsto_nhds.mp c _ pd] with x hx
    rw [abs_sub_comm]
    exact hx
  filter_upwards [bd,gt,fin,cd.eventually (lt_mem_nhds pd)] with x b g h hx
  refine ⟨b,fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact h k (Finset.mem_range.mpr hk)
  have e : (N:ℝ) ≤ k := by exact_mod_cast hk
  rw [min_eq_right (a.le.trans (mul_le_mul_of_nonneg_right e pd.le)),
    min_eq_right (g.le.trans (mul_le_mul_of_nonneg_right e hx.le)),sub_self,abs_zero]
  exact pd

#print axioms clipped
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

