import IU1851OmegaVectorCluster
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Set Filter Function Metric
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- The literal reciprocal-distance vector for a nonempty compact
subset of the actual P; the empty compact set gives the zero vector. -/
theorem compactSubsetP_has_exact_vector {N : Type*} {I : PrintedIdeal N}
    (R : CantorRepresentation I) {F : Set Cantor} (hF : IsCompact F) (hFP : F⊆R.P) :
    ∃ j : N → ℕ, AdmissibleOmegaVector I j ∧
      ∀ U : Set N, (¬ BoundedOn j U) ↔ (accumulation R.e U ∩ F).Nonempty := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hNE
  · refine ⟨fun _ => 0,fun A _ => ⟨0,fun _ _ => le_rfl⟩,?_⟩
    intro U
    simp only [inter_empty,Set.not_nonempty_empty,iff_false,not_not]
    exact ⟨0,fun _ _ => le_rfl⟩
  let _ : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric Cantor
  let j (i : N) := ⌊1 / infDist (R.e i) F⌋₊
  have hClosed : IsClosed F := hF.isClosed
  have hNever (p : Cantor) (hp : p∈F) : p∉range R.e := by
    have hpK : p∈accumulation R.e univ :=
      R.full ▸ (show p∈R.H∪R.P from Or.inr (hFP hp))
    exact accumulation_univ_avoids_discrete_range R.discrete hpK
  have hDist (i : N) : 0 < infDist (R.e i) F := by
    apply (hClosed.notMem_iff_infDist_pos hNE).1
    intro h
    exact hNever (R.e i) h (mem_range_self i)
  have hTest (U : Set N) : (¬ BoundedOn j U) ↔ (accumulation R.e U ∩ F).Nonempty := by
    constructor
    · intro h
      by_contra hn
      apply h
      have hNo (q : Cantor) (hq : q∈closure (R.e '' U)) : q∉F := by
        intro hqF
        rw [closure_eq_union_accumulationSet] at hq
        rcases hq with ⟨i,_,hi⟩ | hp
        · exact hNever q hqF ⟨i,hi⟩
        · exact hn ⟨q,hp,hqF⟩
      rcases U.eq_empty_or_nonempty with rfl | hU
      · exact ⟨0,fun _ hmem => (notMem_empty _ hmem).elim⟩
      have hUCl : (closure (R.e '' U)).Nonempty := (hU.image R.e).mono subset_closure
      have hc : IsCompact (closure (R.e '' U)) := isClosed_closure.isCompact
      obtain ⟨q,hq,hMin⟩ := hc.exists_isMinOn hUCl (continuous_infDist_pt F).continuousOn
      have hd : 0 < infDist q F := (hClosed.notMem_iff_infDist_pos hNE).1 (hNo q hq)
      refine ⟨⌊1/infDist q F⌋₊,fun i hi => ?_⟩
      have hm : infDist q F ≤ infDist (R.e i) F :=
        (isMinOn_iff.1 hMin) _ (subset_closure (mem_image_of_mem R.e hi))
      exact Nat.floor_mono (one_div_le_one_div_of_le hd hm)
    · rintro ⟨p,hp,hpF⟩ ⟨k,hk⟩
      let δ : ℝ := 1 / ((k+1 : ℕ) : ℝ)
      have kPos : 0 < ((k+1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
      have hδ : 0<δ := one_div_pos.2 kPos
      obtain ⟨_,⟨hx,⟨i,hi,rfl⟩⟩, _⟩ :=
        accPt_iff_nhds.1 hp _ (ball_mem_nhds p hδ)
      have hlt := (infDist_le_dist_of_mem hpF).trans_lt (mem_ball.1 hx)
      have hQ : ((k+1 : ℕ) : ℝ) ≤ 1/infDist (R.e i) F :=
        (le_one_div kPos (hDist i)).2 hlt.le
      exact Nat.not_succ_le_self k ((Nat.le_floor hQ).trans (hk i hi))
  refine ⟨j,?_,hTest⟩
  intro A hA
  by_contra hn
  obtain ⟨p,hp,hpF⟩ := (hTest A).1 hn
  exact (Set.disjoint_left.1 R.disjoint (((R.ideal_iff A).1 hA) hp)) (hFP hpF)

#print axioms compactSubsetP_has_exact_vector

end InvariantsUniversality.Return.CountableSeparation
