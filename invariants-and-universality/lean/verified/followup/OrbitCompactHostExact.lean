module
public import OrbitBranchFactorExact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical BoundedContinuousFunction
universe u v
namespace IU.CompactDynamics
noncomputable section

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

def CommonCompactHost (F : Set C(K,K)) : Prop :=
  ∃ (Y : Type u) (t : TopologicalSpace Y),
    letI := t
    CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧
      ∃ U : C(Y,Y), ∀ T ∈ F, Factors U T

omit [CompactSpace K] [Nonempty K] in
theorem factor_iterate {Y : Type v} [TopologicalSpace Y] (U : C(Y,Y))
    (T : C(K,K)) (f : C(Y,K)) (hf : ∀ z, f (U z) = T (f z))
    (z : Y) (n : ℕ) : f ((U^[n]) z) = (T^[n]) (f z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hf,ih]

omit [Nonempty K] in
theorem factor_controls_orbitDelta {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    (U : C(Y,Y)) (S T : C(K,K)) (p q : C(Y,K))
    (ponto : Function.Surjective p) (qonto : Function.Surjective q)
    (hp : ∀ z, p (U z) = S (p z)) (hq : ∀ z, q (U z) = T (q z)) :
    orbitDelta S T ≤ dist p q := by
  have hsub (z : Y) : dist (orbit S (p z)) (orbit T (q z)) ≤ dist p q := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro n
    rw [orbit_apply,orbit_apply,← factor_iterate U S p hp,← factor_iterate U T q hq]
    exact ContinuousMap.dist_apply_le_dist _
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := ponto x
    exact ⟨orbit T (q z),Set.mem_range_self _,hsub z⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := qonto x
    exact ⟨orbit S (p z),Set.mem_range_self _,(dist_comm _ _).trans_le (hsub z)⟩

omit [Nonempty K] in
theorem compactFactors_give_orbitSeparable {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] (U : C(Y,Y)) (F : Set C(K,K))
    (h : ∀ T ∈ F, Factors U T) : OrbitSeparable F := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hh (T : F) := h T.val T.property
  choose f fsur feq using hh
  let S := Set.range f
  let g (d : S) : F := d.property.choose
  have hg (d : S) : f (g d) = d.val := d.property.choose_spec
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense S
  let D' := (fun d : S => (g d).val) '' D
  refine ⟨D',hD.image _,by rintro _ ⟨d,_,rfl⟩; exact (g d).property,?_⟩
  intro T hT ε hε
  let t : F := ⟨T,hT⟩
  let d : S := ⟨f t,Set.mem_range_self t⟩
  obtain ⟨w,hw,hwd⟩ := Metric.mem_closure_iff.mp (hDense d) ε hε
  refine ⟨(g w).val,⟨w,hw,rfl⟩,?_⟩
  have hc := factor_controls_orbitDelta U (g w).val t.val (f (g w)) (f t)
    (fsur _) (fsur _) (feq _) (feq _)
  rw [hg] at hc
  change dist (f t) w.val < ε at hwd
  have hcc : dist w.val (f t) < ε := (dist_comm _ _).trans_lt hwd
  exact hc.trans_lt hcc

omit [Nonempty K] in
theorem commonCompactHost_orbitSeparable (F : Set C(K,K)) (h : CommonCompactHost F) :
    OrbitSeparable F := by
  obtain ⟨Y,t,c,m,U,hU⟩ := h
  let _ : TopologicalSpace Y := t
  let _ : CompactSpace Y := c
  let _ : TopologicalSpace.MetrizableSpace Y := m
  exact compactFactors_give_orbitSeparable U F hU

theorem orbitSeparable_commonCompactHost (F : Set C(K,K)) (h : OrbitSeparable F) :
    CommonCompactHost F := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact ⟨K,inferInstance,inferInstance,inferInstance,ContinuousMap.id K,by simp [hF]⟩
  obtain ⟨D,hDc,_hDF,hD⟩ := h
  obtain ⟨T,hT⟩ := hF
  obtain ⟨A,hA,_⟩ := hD T hT 1 zero_lt_one
  obtain ⟨g,hg⟩ := hDc.exists_eq_range ⟨A,hA⟩
  refine ⟨ProfileTree (nodeSample g),inferInstance,inferInstance,inferInstance,profileTreeShift _,?_⟩
  intro V hV
  have hh (n : ℕ) : ∃ a : ℕ, orbitDelta (g a) V < orbitScale n := by
    obtain ⟨_,hz,hz'⟩ := hD V hV _ (orbitScale_pos n)
    rw [hg] at hz
    obtain ⟨a,rfl⟩ := hz
    exact ⟨a,hz'⟩
  choose a ha using hh
  exact ⟨branchFactor ha,branchFactor_surjective ha,branchFactor_equivariant ha⟩

end
end IU.CompactDynamics
