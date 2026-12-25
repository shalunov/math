module
public import IU1183CollapseSpace
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
set_option maxHeartbeats 1200000
universe u v

/-- Near the collapsed set, horizontal control through a common point suffices
for arbitrary prescribed control in the target, uniformly in the cone variables. -/
theorem control {Y : Type u} {E : Type v} [MetricSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Set Y) (hk : IsClosed K)
    (S : Set (Space K E × Space K E)) (hs : ∀ z, S ∈ 𝓝 (z,z)) :
    ∃ (O : Set Y) (Q : Set (Y × Y)), IsOpen O ∧ K ⊆ O ∧ (∀ y, Q ∈ 𝓝 (y,y)) ∧
      ∀ p q : Y × MetricCone E, ∀ y ∈ O, (p.1,y) ∈ Q → (q.1,y) ∈ Q →
        (project K p, project K q) ∈ S := by
  let W := {p : Y × Y | ∀ c d : MetricCone E,
    (project K (p.1,c),project K (p.2,d)) ∈ S}
  let A := (fun y : Y => (y,y)) ⁻¹' interior W
  have ho : IsOpen A := isOpen_interior.preimage (continuous_id.prodMk continuous_id)
  have hA : K ⊆ A := by
    intro k h
    let z := project K (k,Cone.rim (0:E))
    obtain ⟨V,hV,hv,hsub⟩ := exists_nhds_square (hs z)
    obtain ⟨U,hU,hall⟩ := over z h V (hV.mem_nhds hv)
    have hmem (p : Y × MetricCone E) (hp : p.1 ∈ U) : project K p ∈ V := hall hp
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (prod_mem_nhds hU hU)
      (fun p hp c d => hsub ⟨hmem (p.1,c) hp.1,hmem (p.2,d) hp.2⟩))
  obtain ⟨O,hO,hKO,hcl⟩ := normal_exists_closure_subset hk ho hA
  let B := (interior W)ᶜ
  by_cases hn : B.Nonempty
  · let d (y : Y) := Metric.infDist (y,y) B
    have hd : Continuous d := (Metric.continuous_infDist_pt B).comp
      (continuous_id.prodMk continuous_id)
    have pos (y : Y) (hy : y ∈ closure O) : 0 < d y := by
      apply (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hn).mp
      exact fun hz => hz (hcl hy)
    let Q := {p : Y × Y | dist p.2 p.1 < d p.2} ∪ univ ×ˢ (closure O)ᶜ
    have hQ : IsOpen Q := (isOpen_lt (continuous_snd.dist continuous_fst)
      (hd.comp continuous_snd)).union (isOpen_univ.prod isClosed_closure.isOpen_compl)
    refine ⟨O,Q,hO,hKO,fun y => hQ.mem_nhds ?_,?_⟩
    · by_cases hy : y ∈ closure O
      · exact Or.inl ((dist_self y).trans_lt (pos y hy))
      · exact Or.inr ⟨mem_univ _,hy⟩
    intro p q y hy hp hq
    have dp : dist y p.1 < d y := Or.resolve_right hp (fun h => h.2 (subset_closure hy))
    have dq : dist y q.1 < d y := Or.resolve_right hq (fun h => h.2 (subset_closure hy))
    have h : dist (y,y) (p.1,q.1) < d y := max_lt dp dq
    have hw : (p.1,q.1) ∈ W := by
      by_contra he
      have hm : (p.1,q.1) ∈ B := fun hz => he (interior_subset hz)
      exact h.not_ge (Metric.infDist_le_dist_of_mem hm)
    exact hw p.2 q.2
  · refine ⟨O,univ,hO,hKO,fun _ => univ_mem,fun p q _ _ _ _ => ?_⟩
    have h : (p.1,q.1) ∈ W := interior_subset
      (Classical.byContradiction fun h => hn ⟨(p.1,q.1),h⟩)
    exact h p.2 q.2

#print axioms control
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
