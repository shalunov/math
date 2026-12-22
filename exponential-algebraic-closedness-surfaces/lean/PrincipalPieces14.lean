module
public import TameInverseSheets14
public import SwappedSheets14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14 Trace14
variable {I J : Type} {p q n r N : ℕ}

theorem uniform_join [Fintype J] {T : I → Set (Space n)} (S : J → I → Set (Space n))
    (H : ∀ i, ∃ K B, ∀ x, cover p r K B (S i x)) (H' : ∀ x z, z ∈ T x → ∃ i, z ∈ S i x) :
    ∃ K B, ∀ x, cover p r K B (T x) := by
  classical
  choose k b h using H
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  exact ⟨_,B,fun x => gather (k := k) (fun i => S i x)
    (fun i => increase (h i x) (hB (mem_range_self i))) (H' x)⟩

theorem weaken_cover {K B : ℕ} {S : Set (Space n)} (h : StrongCover p r K B S) : cover p r K B S := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g,fun i j => (hg i j).weak,hc⟩

theorem small_complement {D U : Set (Space 2)} (h : D ⊆ Uᶜ) (hd : Dense U) : DimLE 1 D := by
  apply lower_of_empty
  apply subset_empty_iff.mp
  have h' : interior Uᶜ = ∅ := interior_eq_empty_iff_dense_compl.mpr (by simpa using hd)
  exact (interior_mono h).trans h'.le

theorem coordinate_germ (k : Fin 2) (v : Space 2) (S : Set (Space 2)) (N : ℕ) :
    ∃ h : Space 2 → ℝ, ContDiffAt ℝ N h v ∧ (fun w => w k) =ᶠ[𝓝[S] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k
  refine ⟨L,L.contDiff.contDiffAt,EventuallyEq.rfl,?_⟩
  change |(fderiv ℝ L v) (axis 1)| ≤ 1
  rw [L.fderiv]
  fin_cases k <;> norm_num [L,axis]

theorem low_cover [Fintype I] (un : Local.Unary) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (hr : 0 < r) :
    ∃ K B, ∀ x, cover 2 r K B (orig (f x) '' low f (2*r+1) x) := by
  let N := 2*r+1
  obtain ⟨K,B,H⟩ := principal_log_vector un (low_form hf N) (orig_form hf) hr 1
  refine ⟨K,B,fun x => weaken_cover (H x ?_ (fun v hv => hv.1) ?_)⟩
  · intro v hv i
    fin_cases i
    · exact hv.1 (1 : Fin 3)
    exact hv.1 (2 : Fin 3)
  intro j v hv
  fin_cases j
  · have hF := (smooth_correct N f x).contDiffAt ((smooth_open N f x).mem_nhds hv.2.1)
    refine ⟨f x,hF,EventuallyEq.rfl,?_⟩
    have d := delta_eq_part (hF.differentiableAt (by dsimp [N]; norm_cast)) 1
    simpa only [← d,Nat.cast_one] using hv.2.2
  · rw [Nat.cast_one]; exact coordinate_germ 0 _ _ _
  rw [Nat.cast_one]; exact coordinate_germ 1 _ _ _

theorem exc_cover [Fintype I] (un : Local.Unary) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (N : ℕ) (hr : 0 < r) :
    ∃ K B, ∀ x, cover 2 r K B (orig (f x) '' badSet f N x) := by
  obtain ⟨K,B,H⟩ := image_one (badSet_form hf N) (orig_form hf) (of_unary un) hr
  exact ⟨K,B,fun x => H x (small_complement (fun _ hv => hv.2) (smooth_dense un N hf x)) (fun _ hv => hv.1)⟩

theorem flipped_box {f g : (I → ℝ) → Space 2 → ℝ} {x N v} (h : v ∈ invDom f g N x) :
    inBox (flipped (g x) v) := by
  intro j
  fin_cases j
  · change |v 1| ≤ 1
    have he : f x (xy (v 0) (g x v)) = v 1 := h.2.2.2
    rw [← he]
    exact h.1 (0 : Fin 3)
  · exact h.1 (1 : Fin 3)
  exact h.1 (2 : Fin 3)

theorem inv_good_cover [Fintype I] (un : Local.Unary) {f g : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (hg : SliceGraph true g) (hr : 0 < r) :
    ∃ K B, ∀ x, cover 2 r K B (flipped (g x) '' (invDom f g (2*r+1) x ∩ smoothLocus 0 g x)) := by
  let N := 2*r+1
  let F x := invDom f g N x ∩ smoothLocus 0 g x
  have hF : Format true F := (invDom_form hf hg N).conj (smooth_format 0 hg)
  obtain ⟨K,B,H⟩ := principal_log_vector un hF (flipped_form hg) hr 1
  refine ⟨K,B,fun x => weaken_cover (H x ?_ (fun v hv => flipped_box hv.1) ?_)⟩
  · intro v hv j
    fin_cases j
    · exact flipped_box hv.1 (1 : Fin 3)
    exact flipped_box hv.1 (0 : Fin 3)
  intro j v hv
  fin_cases j
  · rw [Nat.cast_one]; exact coordinate_germ 1 _ _ _
  · rw [Nat.cast_one]; exact coordinate_germ 0 _ _ _
  have hc : ContinuousAt (g x) v := interior_subset (s := {z | ContinuousAt (g x) z}) hv.2
  have hreg : ContDiffAt ℝ N (f x) (chartSwap (g x) v) :=
    (smooth_correct N f x).contDiffAt ((smooth_open N f x).mem_nhds hv.1.2.1)
  have d := delta_eq_part (hreg.differentiableAt (by dsimp [N];norm_cast)) 1
  have large : 1 ≤ |SurfaceSigns.part (f x) (chartSwap (g x) v) 1| := by rw [← d];exact (lt_of_not_ge hv.1.2.2.1).le
  obtain ⟨h,hh,_,he,_,hb⟩ := selector_inverse_germ (show 0<N by dsimp [N];omega) hv
    hc.continuousWithinAt (fun w hw => hw.1.2.2.2) hreg large
  exact ⟨h,hh,he,by simpa only [Nat.cast_one] using hb⟩

theorem inv_bad_cover [Fintype I] (un : Local.Unary) {f g : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) (hg : SliceGraph true g) (N : ℕ) (hr : 0 < r) :
    ∃ K B, ∀ x, cover 2 r K B (flipped (g x) '' (invDom f g N x ∩ (smoothLocus 0 g x)ᶜ)) := by
  obtain ⟨K,B,H⟩ := image_one (F := fun x => invDom f g N x ∩ (smoothLocus 0 g x)ᶜ) ((invDom_form hf hg N).conj (smooth_format 0 hg).neg)
    (flipped_form hg) (of_unary un) hr
  exact ⟨K,B,fun x => H x (small_complement (fun _ hv => hv.2) (smooth_dense un 0 hg x))
    (fun _ hv => flipped_box hv.1)⟩

end EAC.ResultI.Count.HP.Uniform.Generic14
end
