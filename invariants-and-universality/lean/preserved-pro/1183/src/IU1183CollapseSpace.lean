module
public import IU1183Cone
public import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
set_option maxHeartbeats 1200000
universe u v
variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] {K : Set Y}

def radius (K : Set Y) (y : Y) : ℝ := min 1 (infDist y K)

theorem radius_nonneg (K : Set Y) (y : Y) : 0 ≤ radius K y :=
  le_min zero_le_one infDist_nonneg

theorem continuous_radius (K : Set Y) : Continuous (radius K) :=
  continuous_const.min (continuous_infDist_pt K)

/-- The truncated cone bundle. Its fibres over K consist of the vertex. -/
abbrev Space (K : Set Y) (E : Type v) [NormedAddCommGroup E] :=
  {p : Y × MetricCone E // p.2.val.1 ≤ radius K p.1}

def pr (z : Space K E) : Y := z.val.1

theorem continuous_pr : Continuous (pr (K := K) (E := E)) :=
  continuous_subtype_val.fst

private theorem vertex (z : Space K E) (hz : radius K (pr z) = 0) :
    z.val.2.val = (0,0) :=
  dist_eq_zero.mp (le_antisymm ((Cone.vertex_dist _).trans_le (z.2.trans_eq hz)) dist_nonneg)

theorem over (z : Space K E) (hz : pr z ∈ K) (V : Set (Space K E)) (hV : V ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 (pr z), pr ⁻¹' U ⊆ V := by
  have hv := vertex z (by rw [radius,infDist_zero_of_mem hz,min_eq_right zero_le_one])
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ball (pr z) ε, ball_mem_nhds _ hε, fun p hp => he ?_⟩
  change dist (pr p) (pr z) < ε at hp
  change max (dist (pr p) (pr z)) (dist p.val.2.val z.val.2.val) < ε
  rw [hv,Cone.vertex_dist]
  exact max_lt hp ((p.2.trans ((min_le_right _ _).trans (infDist_le_dist_of_mem hz))).trans_lt hp)

variable [NormedSpace ℝ E]

def scale (q : MetricCone E) (s : ℝ) (hs : 0 ≤ s)
    (hl : s * q.val.1 ≤ 1) : MetricCone E :=
  ⟨s • q.val,by
    refine ⟨⟨mul_nonneg hs q.2.1.1,hl⟩,?_⟩
    change ‖s • q.val.2‖ < s * q.val.1 ∨ s • q.val.2 = 0
    rcases hs.eq_or_lt with hs | hs
    · exact Or.inr (by rw [← hs,zero_smul])
    rcases q.2.2 with h | h
    · left
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact mul_lt_mul_of_pos_left h hs
    · right
      rw [h,smul_zero]⟩

def project (K : Set Y) (p : Y × MetricCone E) : Space K E :=
  let h := mul_le_of_le_one_right (radius_nonneg K p.1) p.2.2.1.2
  ⟨(p.1,scale p.2 (radius K p.1) (radius_nonneg K p.1) (h.trans (min_le_left _ _))),h⟩

theorem pr_project (K : Set Y) (p : Y × MetricCone E) :
    pr (project K p) = p.1 := rfl

theorem continuous_project (K : Set Y) : Continuous (project (E := E) K) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  refine continuous_fst.prodMk ?_
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  exact ((continuous_radius K).comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)

private def raisePoint (z : Space K E) : Y × MetricCone E :=
  (pr z,scale z.val.2 (radius K (pr z))⁻¹ (inv_nonneg.mpr (radius_nonneg K _)) (by
    rcases (radius_nonneg K (pr z)).eq_or_lt with h | h
    · rw [← h,inv_zero,zero_mul]
      exact zero_le_one
    rw [inv_mul_le_iff₀ h,mul_one]
    exact z.2))

private theorem project_raise (z : Space K E) : project K (raisePoint z) = z := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change radius K (pr z) • (radius K (pr z))⁻¹ • z.val.2.val = z.val.2.val
  rcases (radius_nonneg K (pr z)).eq_or_lt with h | h
  · rw [vertex z h.symm]
    change _ • _ • (0 : ℝ × E) = 0
    rw [smul_zero,smul_zero]
  exact smul_inv_smul₀ h.ne' _

theorem onto (K : Set Y) : Surjective (project (E := E) K) :=
  fun z => ⟨raisePoint z,project_raise z⟩

private theorem raise_project (p : Y × MetricCone E) (hp : radius K p.1 ≠ 0) :
    raisePoint (project K p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact inv_smul_smul₀ hp p.2.val

theorem away (hc : IsClosed K) (hn : K.Nonempty) (z : Space K E) (hz : pr z ∉ K) :
    ∃ q, project K q = z ∧ ∀ W ∈ 𝓝 q, ∃ V ∈ 𝓝 z, project K ⁻¹' V ⊆ W := by
  have hr : radius K (pr z) ≠ 0 :=
    (lt_min zero_lt_one ((hc.notMem_iff_infDist_pos hn).mp hz)).ne'
  have cr : ContinuousAt (radius K ∘ pr) z :=
    ((continuous_radius K).comp continuous_pr).continuousAt
  have cq : ContinuousAt raisePoint z := by
    refine continuous_pr.continuousAt.prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr ?_)
    exact (cr.inv₀ hr).smul (continuous_subtype_val.comp continuous_subtype_val.snd).continuousAt
  refine ⟨raisePoint z,project_raise z,fun W hW => ?_⟩
  refine ⟨(raisePoint ⁻¹' W) ∩ {w | radius K (pr w) ≠ 0},
    inter_mem (cq.preimage_mem_nhds hW) (cr.eventually_ne hr),?_⟩
  intro p hp
  have hh : raisePoint (project K p) ∈ W := hp.1
  rwa [raise_project p hp.2] at hh

#print axioms continuous_pr
#print axioms pr_project
#print axioms continuous_project
#print axioms onto
#print axioms over
#print axioms away
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
