module
public import IU1183ProductDensity
public import Mathlib.Topology.Metrizable.Uniformity
@[expose] public section
open Set Function Topology TopologicalSpace
open scoped Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

universe u

/-- Picking one point per nonempty basis element produces a dense set. -/
theorem metricDensity_le_of_basis {Y : Type u} [TopologicalSpace Y]
    {B : Set (Set Y)} (hB : IsTopologicalBasis B) : metricDensity Y ≤ #B := by
  let T := {b : B // b.val.Nonempty}
  let f : T → Y := fun b => b.2.choose
  have hd : Dense (range f) := by
    apply hB.dense_iff.mpr
    intro U hU hn
    let b : T := ⟨⟨U,hU⟩,hn⟩
    exact ⟨f b,b.2.choose_spec,mem_range_self b⟩
  exact ((metricDensity_isLeast Y).2 ⟨_,hd,rfl⟩).trans
    (Cardinal.mk_range_le.trans (Cardinal.mk_le_of_injective (f := fun b : T => b.1)
      Subtype.val_injective))

/-- In the infinite-density metrizable case, the weight is the density.
The basis uses a countable family of radii at each point of a least dense set. -/
theorem metricDensity_isLeast_basis (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y]
    (h : ℵ₀ ≤ metricDensity Y) :
    IsLeast {κ | ∃ B : Set (Set Y), IsTopologicalBasis B ∧ #B = κ} (metricDensity Y) := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  obtain ⟨D,hD,hd⟩ := (metricDensity_isLeast Y).1
  let F (p : D × ℕ) := Metric.ball (p.1 : Y) (1 / ((p.2 : ℝ) + 1))
  have hb : IsTopologicalBasis (range F) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨p,rfl⟩
      exact Metric.isOpen_ball
    intro x U hx hu
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨y,hy,hxy⟩ :=
      Metric.mem_closure_iff.mp (hD x) (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨_,mem_range_self (⟨y,hy⟩,n),Metric.mem_ball.mpr hxy,?_⟩
    intro z hz
    apply hsub
    apply Metric.mem_ball.mpr
    have hzy : dist z y < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hz
    rw [dist_comm x y] at hxy
    linarith [dist_triangle z y x]
  refine ⟨⟨_,hb,le_antisymm (Cardinal.mk_range_le.trans ?_)
    (metricDensity_le_of_basis hb)⟩,?_⟩
  · rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,
      Cardinal.lift_aleph0,hd,Cardinal.mul_aleph0_eq h]
  · rintro κ ⟨B,hB,rfl⟩
    exact metricDensity_le_of_basis hB

/-- The numerical alternatives of Toruńczyk 5.1 for a repeated factor.
Both the factor and its countable power have exactly the given weight.
Every tail has the full supremum in the uncountable case. -/
theorem power_weight (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y] [Nonempty Y]
    (h : ℵ₀ ≤ metricDensity Y) :
    IsLeast {κ | ∃ B : Set (Set Y), IsTopologicalBasis B ∧ #B = κ} (metricDensity Y) ∧
    IsLeast {κ | ∃ B : Set (Set (ℕ → Y)), IsTopologicalBasis B ∧ #B = κ} (metricDensity Y) ∧
    (metricDensity Y = ℵ₀ ∨ (ℵ₀ < metricDensity Y ∧
      ∀ n : ℕ, (⨆ _i : {i : ℕ // n < i}, metricDensity Y) = metricDensity Y)) := by
  have he : metricDensity (ℕ → Y) = metricDensity Y := by
    simpa only [Cardinal.lift_uzero,ciSup_const] using
      metricDensity_pi (fun _ : ℕ => Y) (fun _ => h)
  refine ⟨metricDensity_isLeast_basis Y h,?_,?_⟩
  · rw [← he]
    let : MetricSpace Y := metrizableSpaceMetric Y
    have : MetrizableSpace (ℕ → Y) := by infer_instance
    exact metricDensity_isLeast_basis _ (h.trans_eq he.symm)
  · rcases h.eq_or_lt with eq | lt
    · exact Or.inl eq.symm
    refine Or.inr ⟨lt,fun n => ?_⟩
    have : Nonempty {i : ℕ // n < i} := ⟨⟨n+1,Nat.lt_succ_self n⟩⟩
    exact ciSup_const

#print axioms metricDensity_le_of_basis
#print axioms metricDensity_isLeast_basis
#print axioms power_weight
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
