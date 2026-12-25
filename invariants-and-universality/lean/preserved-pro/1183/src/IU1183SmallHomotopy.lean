module
public import IU1183ProductProperties
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UnitInterval
@[expose] public section
open Set Function Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u
set_option maxHeartbeats 600000

/-- A single continuous choice of paths joins pairs of points. On a neighborhood
of the diagonal each whole path lies in one member of the prescribed open cover. -/
theorem small_homotopy {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    (h : MetricExtensor.{u} Y) (U : Set (Set Y)) (ho : ∀ V ∈ U, IsOpen V)
    (hc : ⋃₀ U = univ) :
    ∃ L : (Y × Y) × unitInterval → Y, Continuous L ∧
      (∀ y z, L ((y,z),0) = y) ∧ (∀ y z, L ((y,z),1) = z) ∧
      ∃ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) ∧ ∀ p ∈ R, ∃ V ∈ U, ∀ t, L (p,t) ∈ V := by
  classical
  let : MetricSpace Y := metrizableSpaceMetric Y
  let A := {p : (Y × Y) × unitInterval | p.2 = 0}
  let B := {p : (Y × Y) × unitInterval | p.2 = 1}
  let C := {p : (Y × Y) × unitInterval | p.1.1 = p.1.2}
  have hA : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hB : IsClosed B := isClosed_eq continuous_snd continuous_const
  have hC : IsClosed C := isClosed_eq continuous_fst.fst continuous_fst.snd
  let F (p : (Y × Y) × unitInterval) := if p.2 = 1 then p.1.2 else p.1.1
  have h0 : EqOn F (fun p => p.1.1) (A ∪ C) := by
    intro p hp
    rcases hp with hp | hp
    · exact ite_eq_right (fun h1 => zero_ne_one ((show p.2 = 0 from hp).symm.trans h1))
    · unfold F
      split
      · exact Eq.symm hp
      · rfl
  have h1 : EqOn F (fun p => p.1.2) B := fun _ hp => ite_eq_left hp
  have ht := (continuous_fst.fst.continuousOn.congr h0).union_of_isClosed
    (continuous_fst.snd.continuousOn.congr h1) (hA.union hC) hB
  obtain ⟨L,hL,e⟩ := h ((hA.union hC).union hB) _ (continuousOn_iff_continuous_domRestrict.mp ht)
  have diag (y : Y) (t : unitInterval) : L ((y,y),t) = y :=
    (e ⟨((y,y),t),Or.inl (Or.inr rfl)⟩).trans
      (h0 (show ((y,y),t) ∈ A ∪ C from Or.inr rfl))
  let R := {p : Y × Y | ∃ V ∈ U, ∀ t, L (p,t) ∈ V}
  refine ⟨L,hL,fun y z => ?_,fun y z => ?_,R,fun y => ?_,fun _ hp => hp⟩
  · exact (e ⟨((y,z),0),Or.inl (Or.inl rfl)⟩).trans
      (h0 (show ((y,z),0) ∈ A ∪ C from Or.inl rfl))
  · exact (e ⟨((y,z),1),Or.inr rfl⟩).trans (h1 (show ((y,z),1) ∈ B from rfl))
  · obtain ⟨V,hV,hy⟩ := mem_sUnion.mp (show y ∈ ⋃₀ U by rw [hc]; exact mem_univ _)
    have sub : {(y,y)} ×ˢ (univ : Set unitInterval) ⊆ L ⁻¹' V := by
      rintro ⟨p,t⟩ ⟨hp,_⟩
      have e' : p = (y,y) := hp
      change L (p,t) ∈ V
      rw [e',diag]
      exact hy
    obtain ⟨W,T,hW,_,hw,ht',hst⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ ((ho V hV).preimage hL) sub
    exact Filter.mem_of_superset (hW.mem_nhds (hw (mem_singleton _)))
      fun p hp => ⟨V,hV,fun t => hst ⟨hp,ht' (mem_univ t)⟩⟩

#print axioms small_homotopy
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
