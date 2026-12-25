module
public import IU1183CollapseSpace
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
set_option maxHeartbeats 1200000
universe u v
variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E]

/-- The open part of the cone, allowing the vertex, is a countable
intersection of positivity conditions. -/
private def gap (p : ℝ × E) (n : ℕ) : ℝ :=
  max 0 (max (1 / ((n:ℝ) + 1) - ‖p.2‖) (p.1 - ‖p.2‖))

private theorem continuous_gap (n : ℕ) : Continuous (fun p : ℝ × E => gap p n) :=
  continuous_const.max ((continuous_const.sub continuous_snd.norm).max
    (continuous_fst.sub continuous_snd.norm))

private theorem gap_pos (p : ℝ × E) :
    (∀ n : ℕ, 0 < gap p n) ↔ (‖p.2‖ < p.1 ∨ p.2 = 0) := by
  simp only [gap,lt_max_iff,lt_self_iff_false,false_or,sub_pos]
  constructor
  · intro h
    by_cases hp : p.2 = 0
    · exact Or.inr hp
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hp)
    exact Or.inl ((h n).resolve_left hn.not_gt)
  · rintro (h|h) n
    · exact Or.inr h
    · left
      rw [h,norm_zero]
      positivity

/-- Adjoining reciprocals of the gaps embeds the cone as a closed graph
without changing its topology at the vertex. -/
private def graph (q : MetricCone E) : (ℝ × E) × (ℕ → ℝ) :=
  (q.val, fun n => (gap q.val n)⁻¹)

private theorem closed_graph : IsClosedEmbedding (graph (E := E)) := by
  have cg : Continuous (graph (E := E)) := by
    refine continuous_subtype_val.prodMk (continuous_pi fun n => ?_)
    exact ((continuous_gap n).comp continuous_subtype_val).inv₀
      (fun q => ((gap_pos _).mpr q.2.2 n).ne')
  rw [isClosedEmbedding_iff]
  refine ⟨IsEmbedding.of_comp cg continuous_fst IsEmbedding.subtypeVal,?_⟩
  have he : range (graph (E := E)) =
      {p : (ℝ × E) × (ℕ → ℝ) | p.1.1 ∈ Icc (0:ℝ) 1} ∩
      ⋂ n : ℕ, {p | gap p.1 n * p.2 n = 1} := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      refine ⟨q.2.1,mem_iInter.mpr fun n => ?_⟩
      exact mul_inv_cancel₀ ((gap_pos _).mpr q.2.2 n).ne'
    intro hp
    have heq (n : ℕ) : gap p.1 n * p.2 n = 1 := mem_iInter.mp hp.2 n
    have hg (n : ℕ) : 0 < gap p.1 n := by
      refine lt_of_le_of_ne (le_max_left _ _) ?_
      intro hu
      have h := heq n
      rw [← hu, zero_mul] at h
      exact zero_ne_one h
    refine ⟨⟨p.1,hp.1,(gap_pos _).mp hg⟩,Prod.ext rfl (funext fun n => ?_)⟩
    exact (eq_inv_of_mul_eq_one_right (heq n)).symm
  rw [he]
  exact (isClosed_Icc.preimage continuous_fst.fst).inter
    (isClosed_iInter fun n => isClosed_eq (((continuous_gap n).comp continuous_fst).mul
      ((continuous_apply n).comp continuous_snd)) continuous_const)

theorem cone_complete (E : Type v) [NormedAddCommGroup E] [CompleteSpace E] :
    IsCompletelyMetrizableSpace (MetricCone E) :=
  closed_graph.IsCompletelyMetrizableSpace

theorem complete [IsCompletelyMetrizableSpace Y] [CompleteSpace E] (K : Set Y) :
    IsCompletelyMetrizableSpace (Space K E) := by
  let : IsCompletelyMetrizableSpace (MetricCone E) := cone_complete E
  have h : Continuous (fun p : Y × MetricCone E => p.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd).fst
  exact (isClosed_le h ((continuous_radius K).comp continuous_fst)).isCompletelyMetrizableSpace

#print axioms cone_complete
#print axioms complete
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
