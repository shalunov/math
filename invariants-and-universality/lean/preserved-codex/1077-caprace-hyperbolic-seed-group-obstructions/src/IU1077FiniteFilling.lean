import IU1077FillingLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

/-- A list of additional relations in the fixed seed, not words in a
freely chosen stage alphabet. -/
def Listed (L : Stage) := ∃ F : Set Seed, F.Finite ∧ L.N = normalClosure F

theorem add_finite {L : Stage} (h : Listed L) (R : Set L.Q) (hr : R.Finite) :
    Listed (L.add R) := by
  obtain ⟨F,hf,he⟩ := h
  have onto : Surjective L.π := QuotientGroup.mk'_surjective _
  let T := surjInv onto '' R
  have him : L.π '' T = R := by
    unfold T
    rw [image_image]
    simp only [surjInv_eq,image_id']
  refine ⟨F ∪ T,hf.union (hr.image _),le_antisymm ?_ ?_⟩
  · intro g hg
    change L.π g ∈ normalClosure R at hg
    rw [← him,← Subgroup.map_normalClosure _ _ onto] at hg
    obtain ⟨z,hz,e⟩ := hg
    have hkg : z⁻¹*g ∈ L.N := QuotientGroup.eq.mp e
    rw [he] at hkg
    have a : z ∈ normalClosure (F ∪ T) := normalClosure_mono subset_union_right hz
    have b : z⁻¹*g ∈ normalClosure (F ∪ T) := normalClosure_mono subset_union_left hkg
    simpa only [mul_inv_cancel_left] using mul_mem a b
  apply normalClosure_le_normal
  rintro t (ha|ha)
  · apply L.le_add
    rw [he]
    exact subset_normalClosure ha
  change L.π t ∈ normalClosure R
  rw [← him]
  exact subset_normalClosure (mem_image_of_mem _ ha)

theorem Reached.listed {L : Stage} (h : Reached L) : Listed L := by
  induction h with
  | start => exact ⟨∅,finite_empty,normalClosure_empty.symm⟩
  | odd _ _ _ _ ih =>
    apply add_finite ih
    unfold Level.powerWords
    split
    · exact finite_empty
    exact finite_singleton _
  | even _ _ _ _ ih =>
    exact add_finite ih _ (Level.finite_force ..)

theorem finite_stop (h : Stops) :
    ∃ L : Stage, Listed L ∧ Reached L ∧ ∃ n : ℕ,
      (∃ g : Seed, PowerStop L n g) ∨ (∃ H : Subgroup Seed, ForceStop L n H) := by
  obtain ⟨L,r,h⟩ := h
  exact ⟨L,r.listed,r,h⟩

end
end IU1077.Cap.Filling
