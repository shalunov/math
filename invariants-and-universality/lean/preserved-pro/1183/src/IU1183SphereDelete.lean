module
public import IU1183SphereSupport
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

variable {X : Type*} [TopologicalSpace X]

def move (j : ℓ²(I,ℝ) → X) (g : ℓ²(I,ℝ) → ℓ²(I,ℝ)) : X → X :=
  Function.extend j (j ∘ g) id

theorem move_on {j : ℓ²(I,ℝ) → X} (hj : IsOpenEmbedding j) (g : ℓ²(I,ℝ) → ℓ²(I,ℝ)) (x) :
    move j g (j x) = j (g x) := hj.injective.extend_apply _ _ _

omit [TopologicalSpace X] in
theorem move_off {j : ℓ²(I,ℝ) → X} (g : ℓ²(I,ℝ) → ℓ²(I,ℝ)) {y : X} (h : y ∉ range j) :
    move j g y = y := extend_apply' _ _ _ h

theorem move_cont {j : ℓ²(I,ℝ) → X} (hj : IsOpenEmbedding j)
    {T : Set X} (hT : IsClosed T) (ht : T ⊆ range j) (hb : ∀ x, gauge e x ≤ 1 → j x ∈ T)
    {g : ℓ²(I,ℝ) → ℓ²(I,ℝ)} (hfix : ∀ x, 1 ≤ gauge e x → g x = x) (y : X)
    (hg : ∀ x, j x = y → ContinuousAt g x) : ContinuousAt (move j g) y := by
  by_cases hy : y ∈ range j
  · obtain ⟨x,rfl⟩ := hy
    apply hj.continuousAt_iff.mp
    have he : move j g ∘ j = j ∘ g := funext (move_on hj g)
    rw [he]
    exact hj.continuous.continuousAt.comp (hg x rfl)
  refine continuousAt_id.congr ?_
  filter_upwards [hT.isOpen_compl.mem_nhds (show y ∈ Tᶜ from fun h => hy (ht h))] with x hx
  by_cases hm : x ∈ range j
  · obtain ⟨z,rfl⟩ := hm
    rw [move_on hj,hfix _ (le_of_not_gt fun h => hx (hb z h.le))]
    rfl
  exact (move_off g hm).symm

include e in
/-- Remove a point inside a Hilbert chart, keeping every point outside
the chart fixed. The embedding and its continuous inverse are explicit. -/
theorem puncture [RegularSpace X] {f : ℓ²(I,ℝ) → X} (hf : IsOpenEmbedding f) :
    Nonempty (X ≃ₜ (↑({f 0}ᶜ : Set X))) := by
  obtain ⟨j,hj,h0,T,hT,ht,hb⟩ := local_chart e hf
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
    continuous_invFun := ?_ }⟩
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

#print axioms puncture
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
