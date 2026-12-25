module
public import IU1183Projection
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Topology TopologicalSpace Metric
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1100000

/-- Metric cone in bounded coordinates. The positive slice at height t
uses the open ball of radius t. Distance to the vertex is the height. -/
abbrev MetricCone (E : Type v) [NormedAddCommGroup E] :=
  {p : ℝ × E // p.1 ∈ Icc (0:ℝ) 1 ∧ (‖p.2‖ < p.1 ∨ p.2 = 0)}

namespace Cone
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type u} [TopologicalSpace Y]

def rim (h : E) : MetricCone E :=
  ⟨(1,(Homeomorph.unitBall h).val),⟨zero_le_one,le_rfl⟩,
    Or.inl (mem_ball_zero_iff.mp (Homeomorph.unitBall h).property)⟩

theorem rim_closed : IsClosedEmbedding (rim (E := E)) := by
  rw [isClosedEmbedding_iff]
  constructor
  · have hc : Continuous (rim (E := E)) :=
      (continuous_const.prodMk (continuous_subtype_val.comp Homeomorph.unitBall.continuous)).subtype_mk _
    exact IsEmbedding.of_comp hc
      (show Continuous (fun p : MetricCone E => p.val.2) from continuous_subtype_val.snd)
      (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding)
  · have eq : range (rim (E := E)) = {p : MetricCone E | p.val.1 = 1} := by
      ext p
      constructor
      · rintro ⟨h,rfl⟩
        rfl
      intro hp
      have ht : p.val.1 = 1 := hp
      have h : ‖p.val.2‖ < 1 := by
        rcases p.2.2 with h | h
        · exact h.trans_eq ht
        · rw [h,norm_zero]
          exact zero_lt_one
      let b : ball (0:E) 1 := ⟨p.val.2,mem_ball_zero_iff.mpr h⟩
      refine ⟨Homeomorph.unitBall.symm b,Subtype.ext (Prod.ext ht.symm ?_)⟩
      exact congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply b)
    rw [eq]
    exact isClosed_eq continuous_subtype_val.fst continuous_const

omit [NormedSpace ℝ E] in
theorem vertex_dist (q : MetricCone E) : dist q.val (0,0) = q.val.1 := by
  have hn : ‖q.val.2‖ ≤ q.val.1 := by
    rcases q.2.2 with h | h
    · exact h.le
    · rw [h,norm_zero]
      exact q.2.1.1
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg q.2.1.1,dist_zero_right,max_eq_left hn]

def shrink (q : MetricCone E) (s : ℝ) (hs : 0 < s) (hl : s ≤ 1 / 2) : MetricCone E :=
  ⟨((1-s)*q.val.1,(1-s) • q.val.2),by
    have ht : 0 < 1-s := by linarith
    refine ⟨⟨mul_nonneg ht.le q.2.1.1,
      (mul_le_of_le_one_left q.2.1.1 (by linarith : 1-s ≤ 1)).trans q.2.1.2⟩,?_⟩
    rcases q.2.2 with h | h
    · left
      change ‖(1-s) • q.val.2‖ < (1-s) * q.val.1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_lt_mul_of_pos_left h ht
    · right
      exact show (1-s) • q.val.2 = 0 by rw [h,smul_zero]⟩

theorem shrink_dist (q : MetricCone E) (s : ℝ) (hs : 0 < s) (hl : s ≤ 1 / 2) :
    dist q (shrink q s hs hl) ≤ s := by
  have h : dist q.val (0,0) ≤ 1 := (vertex_dist q).trans_le q.2.1.2
  change dist q.val ((1-s) • q.val) ≤ s
  rw [dist_eq_norm,sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  exact mul_le_of_le_one_right hs.le (by rwa [show ((0,0):ℝ × E) = 0 from rfl,dist_zero_right] at h)

private theorem tolerance {D : Type*} [MetricSpace D] {R : Set (D × D)}
    (hR : ∀ x, R ∈ 𝓝 (x,x)) :
    ∃ t : D → ℝ, Continuous t ∧ (∀ x, 0 < t x) ∧ (∀ x, t x ≤ 1/2) ∧
      ∀ x y, dist x y ≤ t x → (x,y) ∈ R ∧ t y ≤ 2*t x := by
  let B := (interior R)ᶜ
  by_cases h : B.Nonempty
  · let d := fun x : D => infDist (x,x) B
    have hd (x : D) : 0 < d x := (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos h).mp
      (fun hx => hx (mem_interior_iff_mem_nhds.mpr (hR x)))
    refine ⟨fun x => min (1/2) (d x/2),continuous_const.min
      (((continuous_infDist_pt B).comp (continuous_id.prodMk continuous_id)).div_const _),
      fun x => lt_min (by norm_num) (half_pos (hd x)),fun x => min_le_left _ _,?_⟩
    intro x y hxy
    have hb := hxy.trans (min_le_right _ _)
    constructor
    · by_contra hn
      have hh : d x ≤ dist (x,x) (x,y) :=
        infDist_le_dist_of_mem (show (x,y) ∈ B from fun he => hn (interior_subset he))
      rw [dist_prod_same_left] at hh
      linarith [hd x]
    · have hh : d y ≤ d x + dist (y,y) (x,x) := infDist_le_infDist_add_dist
      rw [Prod.dist_eq,max_self,dist_comm y x] at hh
      change min (1/2) (d y / 2) ≤ 2 * min (1/2) (d x / 2)
      rcases le_total (1/2 : ℝ) (d x/2) with hl | hl
      · rw [min_eq_left hl]
        exact (min_le_left _ _).trans (by norm_num)
      · rw [min_eq_right hl]
        exact (min_le_right _ _).trans (by linarith [hd x])
  · exact ⟨fun _ => 1/2,continuous_const,fun _ => by norm_num,fun _ => le_rfl,
      fun x y _ => ⟨interior_subset (Classical.byContradiction fun he => h ⟨(x,y),he⟩),
        by norm_num⟩⟩

/-- A closed height inequality keeps the closure of the displaced image
away from the upper slice, with variable control over the entire space. -/
theorem strong_rim [MetrizableSpace Y] :
    StrongZ {p : Y × MetricCone E | p.2.val.1 = 1} := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  have hc : Continuous (fun p : Y × MetricCone E => p.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd).fst
  refine ⟨isClosed_eq hc continuous_const,fun R hR => ?_⟩
  obtain ⟨t,ht,hp,hl,hb⟩ := tolerance hR
  let f := fun p : Y × MetricCone E => (p.1,shrink p.2 (t p) (hp p) (hl p))
  have close (p) : (p,f p) ∈ R ∧ t (f p) ≤ 2*t p := by
    apply hb
    change dist (p.1,p.2) (p.1,shrink p.2 (t p) (hp p) (hl p)) ≤ t p
    rw [dist_prod_same_left]
    exact shrink_dist _ _ _ _
  refine ⟨f,continuous_fst.prodMk ?_,fun p => (close p).1,?_⟩
  · exact (((continuous_const.sub ht).mul hc).prodMk
      ((continuous_const.sub ht).smul (continuous_subtype_val.comp continuous_snd).snd)).subtype_mk _
  · have sub : range f ⊆ {p | p.2.val.1 ≤ 1 - t p / 2} := by
      rintro _ ⟨p,rfl⟩
      change (1-t p)*p.2.val.1 ≤ 1 - t (f p) / 2
      refine (mul_le_of_le_one_right (by linarith [hl p] : 0 ≤ 1-t p) p.2.2.1.2).trans ?_
      linarith [(close p).2]
    have h := closure_minimal sub (isClosed_le hc (continuous_const.sub (ht.div_const _)))
    apply disjoint_left.mpr
    intro p hx he
    have hm : p.2.val.1 ≤ 1 - t p / 2 := h hx
    exact (ne_of_lt (hm.trans_lt (sub_lt_self _ (half_pos (hp p))))) he

#print axioms rim_closed
#print axioms vertex_dist
#print axioms strong_rim
end Cone
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

