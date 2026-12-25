module
public import IU1183SphereRoot
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

open Metric

def small : Set ℓ²(I,ℝ) := {x | gauge e x ^ 2 + ‖x‖ ^ 2 ≤ 1}

theorem small_closed : IsClosed (small e) :=
  isClosed_le (((cont_gauge e).pow 2).add (continuous_norm.pow 2)) continuous_const

theorem small_ball : small e ⊆ ball 0 1 := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  change gauge e x ^ 2 + ‖x‖ ^ 2 ≤ 1 at hx
  by_cases hz : x = 0
  · rw [hz,norm_zero]
    exact zero_lt_one
  have hp := sq_pos_of_pos (gauge_pos e hz)
  nlinarith

def compress (x : ℓ²(I,ℝ)) : ℓ²(I,ℝ) := Homeomorph.unitBall x

theorem compress_open : IsOpenEmbedding (compress (I := I)) :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding

theorem compress_range : ball (0 : ℓ²(I,ℝ)) 1 ⊆ range compress := by
  intro x hx
  exact ⟨Homeomorph.unitBall.symm ⟨x,hx⟩,congrArg Subtype.val
    (Homeomorph.unitBall.apply_symm_apply ⟨x,hx⟩)⟩

theorem compress_small {x : ℓ²(I,ℝ)} (h : gauge e x ≤ 1) : compress x ∈ small e := by
  let s := Real.sqrt (1 + ‖x‖ ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have he : s ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hc : compress x = s⁻¹ • x := OpenPartialHomeomorph.univUnitBall_apply x
  change gauge e (compress x) ^ 2 + ‖compress x‖ ^ 2 ≤ 1
  rw [hc,gauge_smul e _ (inv_pos.mpr hs),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    mul_pow,mul_pow,← mul_add,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < s^2),he]
  nlinarith [gauge_nonneg e x]

variable {X : Type*} [TopologicalSpace X] [RegularSpace X]

/-- Compress the support into a chart with closure inside its open image.
The closed support control handles boundary points even without local compactness. -/
theorem local_chart {f : ℓ²(I,ℝ) → X} (hf : IsOpenEmbedding f) :
    ∃ j : ℓ²(I,ℝ) → X, IsOpenEmbedding j ∧ j 0 = f 0 ∧
      ∃ T : Set X, IsClosed T ∧ T ⊆ range j ∧ ∀ x, gauge e x ≤ 1 → j x ∈ T := by
  obtain ⟨A,hA,ha,hs⟩ := exists_mem_nhds_isClosed_subset
    (hf.isOpen_range.mem_nhds (mem_range_self (f := f) 0))
  obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.mp (hf.continuous.continuousAt hA)
  let k := f ∘ (Homeomorph.smulOfNeZero r hr.ne' : ℓ²(I,ℝ) ≃ₜ ℓ²(I,ℝ))
  have hk : IsOpenEmbedding k := hf.comp (Homeomorph.smulOfNeZero _ _).isOpenEmbedding
  have hs' : A ⊆ range k := by
    intro a h
    obtain ⟨x,rfl⟩ := hs h
    exact ⟨_,congrArg f ((Homeomorph.smulOfNeZero r hr.ne').apply_symm_apply x)⟩
  have ht : k '' small e ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    apply hrA
    change dist (r • x) 0 < r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp (small_ball e hx))
  refine ⟨k ∘ compress,hk.comp compress_open,?_,closure (k '' small e),isClosed_closure,?_,
    fun _ h => subset_closure (mem_image_of_mem k (compress_small e h))⟩
  · change f (r • (Homeomorph.unitBall (0 : ℓ²(I,ℝ)) : ℓ²(I,ℝ))) = f 0
    rw [Homeomorph.coe_unitBall_apply_zero,smul_zero]
  · intro z hz
    obtain ⟨x,rfl⟩ := hs' (closure_minimal ht ha hz)
    have hx : x ∈ closure (small e) := by
      rw [hk.toIsEmbedding.closure_eq_preimage_closure_image]
      exact hz
    rw [(small_closed e).closure_eq] at hx
    obtain ⟨y,rfl⟩ := compress_range (small_ball e hx)
    exact ⟨y,rfl⟩

#print axioms local_chart
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
