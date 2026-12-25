module
public import IU1183MetricDensity
@[expose] public section
open Set Function Filter Topology
open scoped Cardinal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

universe u v

theorem metricDensity_homeomorph {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    Cardinal.lift.{v} (metricDensity Y) = Cardinal.lift.{u} (metricDensity Z) :=
  le_antisymm (metricDensity_le_of_denseRange e.symm.continuous e.symm.surjective.denseRange)
    (metricDensity_le_of_denseRange e.continuous e.surjective.denseRange)

variable {I : Type u} {Y : I → Type v} [∀ i, TopologicalSpace (Y i)]

/-- Finite updates from dense coordinate sets give a dense subset of the
product. The net of updates is eventually constant in each coordinate. -/
theorem finiteUpdates_dense (z : ∀ i, Y i) {D : ∀ i, Set (Y i)} (hD : ∀ i, Dense (D i)) :
    ∃ F : List (Σ i, D i) → ∀ i, Y i, DenseRange F := by
  let F (l : List (Σ i, D i)) : ∀ i, Y i :=
    l.foldr (fun p x => update x p.1 p.2.1) z
  have hsub : univ.pi D ⊆ closure (range F) := by
    intro x hx
    have hmatch (s : Finset I) : ∃ l, ∀ i ∈ s, F l i = x i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨[],by simp⟩
      | @insert j s _ ih =>
        obtain ⟨l,hl⟩ := ih
        refine ⟨⟨j,x j,hx j (mem_univ j)⟩ :: l,?_⟩
        intro i hi
        change update (F l) j (x j) i = x i
        by_cases he : i = j
        · subst i
          exact update_self _ _ _
        · rw [update_of_ne he]
          exact hl i ((Finset.mem_insert.mp hi).resolve_left he)
    choose l hl using hmatch
    have ht : Tendsto (fun s => F (l s)) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
      exact hl s i (hs (Finset.mem_singleton_self i))
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun s => mem_range_self (l s))
  refine ⟨F,?_⟩
  have hd : Dense (closure (range F)) :=
    (dense_pi (s := D) univ (fun i _ => hD i)).mono hsub
  simpa only [DenseRange,dense_iff_closure_eq,closure_closure] using hd

/-- For a nonempty countable product of nonempty spaces of infinite density,
the density is exactly the supremum, including when it is not attained. -/
theorem metricDensity_pi [Countable I] [Nonempty I] (Y : I → Type v)
    [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (Y i)]
    (h : ∀ i, ℵ₀ ≤ metricDensity (Y i)) :
    metricDensity (∀ i, Y i) = ⨆ i, Cardinal.lift.{u} (metricDensity (Y i)) := by
  apply le_antisymm
  · have hleast (i : I) := (metricDensity_isLeast (Y i)).1
    choose D hD hd using hleast
    let z (i : I) : Y i := Classical.choice inferInstance
    obtain ⟨F,hF⟩ := finiteUpdates_dense z hD
    let i₀ : I := Classical.choice inferInstance
    have : Nonempty (Σ i, D i) := ⟨⟨i₀,(hD i₀).nonempty.to_subtype.some⟩⟩
    have hi : ℵ₀ ≤ ⨆ i, Cardinal.lift.{u} (metricDensity (Y i)) :=
      le_ciSup_of_le Cardinal.bddAbove_of_small i₀ (Cardinal.aleph0_le_lift.mpr (h i₀))
    refine ((metricDensity_isLeast _).2 ⟨_,hF,rfl⟩).trans (Cardinal.mk_range_le.trans ?_)
    rw [Cardinal.mk_list_eq_max_mk_aleph0, Cardinal.mk_sigma]
    refine max_le ((Cardinal.sum_le_lift_mk_mul_iSup_lift _).trans ?_) hi
    simp_rw [hd]
    have hc : Cardinal.lift.{v} #I ≤ ℵ₀ := by
      simpa only [Cardinal.lift_aleph0] using
        (Cardinal.lift_le.{v}.mpr (Cardinal.mk_le_aleph0 (α := I)))
    exact (mul_le_mul_left hc _).trans_eq (Cardinal.aleph0_mul_eq hi)
  · apply ciSup_le'
    intro i
    have honto : Surjective (fun x : ∀ j, Y j => x i) := surjective_eval i
    have ht := metricDensity_le_of_denseRange (continuous_apply i) honto.denseRange
    rwa [Cardinal.lift_umax.{v,u},Cardinal.lift_id'.{v,u}] at ht

#print axioms metricDensity_homeomorph
#print axioms finiteUpdates_dense
#print axioms metricDensity_pi
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
