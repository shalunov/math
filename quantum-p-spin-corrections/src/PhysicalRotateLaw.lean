module

public import PhysicalRotate
public import Mathlib.MeasureTheory.Measure.Haar.Unique
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem translated_Ioc (a b d : ℝ) :
    MeasurePreserving (fun s : ℝ => s+d) (volume.restrict (Set.Ioc a b))
      (volume.restrict (Set.Ioc (a+d) (b+d))) := by
  have hv := measurePreserving_add_right (volume : Measure ℝ) d
  refine ⟨hv.measurable,?_⟩
  have he : (fun s : ℝ => s+d) ⁻¹' Set.Ioc (a+d) (b+d) = Set.Ioc a b := by
    ext s
    simp only [Set.mem_preimage,Set.mem_Ioc,add_lt_add_iff_right,add_le_add_iff_right]
  rw [← he,← Measure.restrict_map hv.measurable measurableSet_Ioc,hv.map_eq]

theorem restrict_Ioc_cut {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Set.Ioc a c) =
      volume.restrict (Set.Ioc a b)+volume.restrict (Set.Ioc b c) := by
  have he : Set.Ioc a c = Set.Ioc a b ∪ Set.Ioc b c := by
    ext x
    simp only [Set.mem_Ioc,Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt x b with hb|hb
      · exact Or.inl ⟨h.1,hb⟩
      · exact Or.inr ⟨hb,h.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hbc⟩
      · exact ⟨hab.trans_lt h.1,h.2⟩
  rw [he,Measure.restrict_union (Set.disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.1) measurableSet_Ioc]

theorem circle_clock_meas (T r : ℝ) : Measurable (onCircle T r) := by
  unfold onCircle
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.sub_const _) ((measurable_id.add_const _).sub_const _)

theorem circle_clock_preserves {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) :
    MeasurePreserving (onCircle T r) (Latest.timeLaw T) (Latest.timeLaw T) := by
  refine ⟨circle_clock_meas T r,?_⟩
  unfold Latest.timeLaw
  rw [← restrict_Ioc_eq_restrict_Icc,restrict_Ioc_cut hr hrt,
    Measure.map_add _ _ (circle_clock_meas T r)]
  have h₁ : ((volume : Measure ℝ).restrict (Set.Ioc 0 r)).map (onCircle T r) =
      (volume : Measure ℝ).restrict (Set.Ioc (T-r) T) := by
    rw [Measure.map_congr (f:=onCircle T r) (g:=fun s => s+(T-r))
      ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => by
        dsimp [onCircle]; rw [if_neg (not_lt.mpr hs.2)]; ring))]
    simpa only [zero_add,show r+(T-r)=T by ring] using (translated_Ioc 0 r (T-r)).map_eq
  have h₂ : ((volume : Measure ℝ).restrict (Set.Ioc r T)).map (onCircle T r) =
      (volume : Measure ℝ).restrict (Set.Ioc 0 (T-r)) := by
    rw [Measure.map_congr (f:=onCircle T r) (g:=fun s => s+(-r))
      ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => by
        dsimp [onCircle]; rw [if_pos hs.1]; ring))]
    simpa only [add_neg_cancel,sub_eq_add_neg] using (translated_Ioc r T (-r)).map_eq
  rw [h₁,h₂,add_comm,← restrict_Ioc_cut (sub_nonneg.mpr hrt) (by linarith)]
  exact restrict_Ioc_cut hr hrt

theorem rotate_rect_preserves {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) :
    MeasurePreserving (rotateClocks (ι:=ι) T r) (Latest.rect ι T) (Latest.rect ι T) := by
  haveI : IsFiniteMeasure (Latest.timeLaw T) := by unfold Latest.timeLaw; infer_instance
  exact measurePreserving_pi (fun _ => Latest.timeLaw T) (fun _ => Latest.timeLaw T)
    (fun _ => circle_clock_preserves hr hrt)

theorem parity_twice (x : Spin n) (d : Profile n) :
    Labels.parity (Labels.parity x d) d = x := by
  funext i
  unfold Labels.parity
  cases x i <;> by_cases h : d i%2 = 1 <;> simp [h]

theorem start_rotation_is_perm (c : ι → Fin n) (u : ι → ℝ) (r : ℝ) :
    Function.Involutive (fun x => atTime c x u r) := by
  intro x
  exact parity_twice x (prefixCounts c u r)

theorem original_clock_rotation_fair {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T)
    (c : ι → Fin n) (F : Spin n → ((ι → ℝ) → ℝ≥0∞)) (hF : ∀ x, Measurable (F x)) :
    (∫⁻ u, ∑ x, F (atTime c x u r) (rotateClocks T r u) ∂Latest.rect ι T) =
      ∫⁻ u, ∑ x, F x u ∂Latest.rect ι T := by
  have hp (u : ι → ℝ) :
      (∑ x, F (atTime c x u r) (rotateClocks T r u)) = ∑ x, F x (rotateClocks T r u) := by
    exact Equiv.sum_comp (start_rotation_is_perm c u r).toPerm (fun x => F x (rotateClocks T r u))
  simp_rw [hp]
  exact (rotate_rect_preserves (ι:=ι) hr hrt).lintegral_comp (Finset.measurable_sum _ fun x _ => hF x)

#print axioms circle_clock_preserves
#print axioms rotate_rect_preserves
#print axioms original_clock_rotation_fair
end Paper3.PhysicalGlue

