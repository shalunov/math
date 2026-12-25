module
public import IU1183SphereDelete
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

variable {X : Type*} [TopologicalSpace X]

section
variable [RegularSpace X]

/-- Compress the support into a chart with closure inside its open image.
The closed support control handles boundary points even without local compactness. -/
private theorem chart_inside {f : ℓ²(I,ℝ) → X} (hf : IsOpenEmbedding f) :
    ∃ j : ℓ²(I,ℝ) → X, IsOpenEmbedding j ∧ j 0 = f 0 ∧ range j ⊆ range f ∧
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
  refine ⟨k ∘ compress,hk.comp compress_open,?_,?_,closure (k '' small e),isClosed_closure,?_,
    fun _ h => subset_closure (mem_image_of_mem k (compress_small e h))⟩
  · change f (r • (Homeomorph.unitBall (0 : ℓ²(I,ℝ)) : ℓ²(I,ℝ))) = f 0
    rw [Homeomorph.coe_unitBall_apply_zero,smul_zero]
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := hs' (closure_minimal ht ha hz)
    have hx : x ∈ closure (small e) := by
      rw [hk.toIsEmbedding.closure_eq_preimage_closure_image]
      exact hz
    rw [(small_closed e).closure_eq] at hx
    obtain ⟨y,rfl⟩ := compress_range (small_ball e hx)
    exact ⟨y,rfl⟩

end

include e in
/-- Remove a point inside a Hilbert chart, keeping every point outside
the chart fixed. The embedding and its continuous inverse are explicit. -/
theorem puncture_fixed [RegularSpace X] {f : ℓ²(I,ℝ) → X} (hf : IsOpenEmbedding f) :
    ∃ d : X ≃ₜ (↑({f 0}ᶜ : Set X)), ∀ x, x ∉ range f → (d x).val = x := by
  obtain ⟨j,hj,h0,hsub,T,hT,ht,hb⟩ := chart_inside e hf
  have hn (x : X) : move j (del e) x ≠ f 0 := by
    rw [← h0]
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      rw [move_on hj]
      exact hj.injective.ne (del_ne _ _)
    rw [move_off _ hx]
    exact fun h => hx ⟨0,h.symm⟩
  have hc : Continuous (move j (del e)) := continuous_iff_continuousAt.mpr
    (fun x => move_cont e hj hT ht hb (fun _ h => (fixed e h).1) x
      (fun _ _ => (del_cont e).continuousAt))
  refine ⟨{
    toFun := fun x => ⟨move j (del e) x,hn x⟩
    invFun := fun x => move j (fill e) x.val
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hc.subtype_mk _
    continuous_invFun := ?_ },?_⟩
  · intro x
    change move j (fill e) (move j (del e) x) = x
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      rw [move_on hj,move_on hj,fill_del]
    rw [move_off _ hx,move_off _ hx]
  · rintro ⟨x,hx⟩
    have hne : x ≠ f 0 := hx
    apply Subtype.ext
    change move j (del e) (move j (fill e) x) = x
    by_cases hr : x ∈ range j
    · obtain ⟨y,rfl⟩ := hr
      have hny : y ≠ 0 := by rintro rfl; exact hne h0
      rw [move_on hj,move_on hj,del_fill e hny]
    rw [move_off _ hr,move_off _ hr]
  · refine continuous_iff_continuousAt.mpr (fun x => ?_)
    have hinv : ContinuousAt (move j (fill e)) x.val := by
      refine move_cont e hj hT ht hb (fun _ h => (fixed e h).2) x.val ?_
      intro z hz
      apply fill_cont
      rintro rfl
      exact x.property (hz.symm.trans h0)
    exact hinv.comp continuous_subtype_val.continuousAt

  · exact fun _ hx => move_off _ (fun h => hx (hsub h))

#print axioms puncture_fixed
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
