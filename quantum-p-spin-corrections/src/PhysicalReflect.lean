module

public import PhysicalMask
public import PhysicalRotateLaw
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Interval
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι]

def reflectClocks (L : ℝ) (u : ι → ℝ) : ι → ℝ := fun j => L-u j

theorem reflected_state (c : ι → Fin n) (x : Spin n) (u : ι → ℝ) (L t : ℝ)
    (h : ∀ j, u j ≠ L-t) :
    atTime c (finalSpin c x) (reflectClocks L u) t = atTime c x u (L-t) := by
  have he : prefixCounts c u (L-t) + prefixCounts c (reflectClocks L u) t = Labels.multiplicity c := by
    funext i
    simp only [prefixCounts,Pi.add_apply,Labels.multiplicity,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hc : c j=i
    · simp only [hc,true_and,if_true,reflectClocks]
      by_cases ht : u j ≤ L-t
      · have hn : ¬L-u j≤t := by have hh := lt_of_le_of_ne ht (h j); linarith
        simp [ht,hn]
      · have hh : L-u j ≤ t := by linarith [lt_of_not_ge ht]
        simp [ht,hh]
    · simp [hc]
  change Labels.parity (Labels.parity x (Labels.multiplicity c)) (prefixCounts c (reflectClocks L u) t) = _
  rw [← he,parity_add,parity_twice]
  rfl

theorem reflected_final (c : ι → Fin n) (x : Spin n) :
    finalSpin c (finalSpin c x) = x :=
  parity_twice x (Labels.multiplicity c)

theorem no_reflected_tie (L : ℝ) (u : ι → ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, u j ≠ L-t := by
  apply ae_all_iff.mpr
  intro j
  have he : {t : ℝ | ¬u j ≠ L-t} = {L-u j} := by
    ext t
    simp only [Set.mem_setOf_eq,not_not,Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [ae_iff,he]
  exact measure_singleton _

theorem reflect_work (V : Spin n → ℝ) (c : ι → Fin n) (x : Spin n) (u : ι → ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    work V c (finalSpin c x) L (reflectClocks L u) = work V c x L u := by
  unfold work
  have he : (∫ t in Set.Icc (0:ℝ) L, V (atTime c (finalSpin c x) (reflectClocks L u) t)) =
      ∫ t in Set.Icc (0:ℝ) L, V (atTime c x u (L-t)) := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae (no_reflected_tie L u)).mono (fun t ht =>
      congrArg V (reflected_state c x u L t ht))
  rw [he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,
    ← intervalIntegral.integral_of_le hL]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun t => V (atTime c x u t)) (a:=0) (b:=L) L

theorem reflect_feature_mean (p : ℕ) (k : Profile n) (x : Spin n) (u : OpenSlots k → ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    openFeatureMean p L k (finalSpin (site k) x) (reflectClocks L u) = openFeatureMean p L k x u := by
  unfold openFeatureMean
  congr 1
  have he : (∫ t in Set.Icc (0:ℝ) L, FrozenUpper.physical_feature p
        (atTime (site k) (finalSpin (site k) x) (reflectClocks L u) t)) =
      ∫ t in Set.Icc (0:ℝ) L, FrozenUpper.physical_feature p (atTime (site k) x u (L-t)) := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae (no_reflected_tie L u)).mono (fun t ht =>
      congrArg (FrozenUpper.physical_feature p) (reflected_state (site k) x u L t ht))
  change (∫ t in Set.Icc (0:ℝ) L, FrozenUpper.physical_feature p (atTime (site k) (finalSpin (site k) x) (reflectClocks L u) t)) =
    ∫ t in Set.Icc (0:ℝ) L, FrozenUpper.physical_feature p (atTime (site k) x u t)
  rw [he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,
    ← intervalIntegral.integral_of_le hL]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun t => FrozenUpper.physical_feature p (atTime (site k) x u t)) (a:=0) (b:=L) L

theorem reflect_clock_preserves (L : ℝ) :
    MeasurePreserving (fun t : ℝ => L-t) (Latest.timeLaw L) (Latest.timeLaw L) := by
  have hp := (measurePreserving_add_left (volume : Measure ℝ) L).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h₁ : Measurable (fun t : ℝ => L-t) := measurable_const.sub measurable_id
  have h₂ : Measure.map (fun t : ℝ => L-t) volume = volume := by simpa [Function.comp_def,sub_eq_add_neg] using hp.map_eq
  refine ⟨h₁,?_⟩
  have he : (fun t : ℝ => L-t) ⁻¹' Set.Icc 0 L = Set.Icc 0 L := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  unfold Latest.timeLaw
  conv_lhs => rw [← he,← Measure.restrict_map h₁ measurableSet_Icc,h₂]

theorem reflect_rect_preserves (L : ℝ) :
    MeasurePreserving (reflectClocks (ι:=ι) L) (Latest.rect ι L) (Latest.rect ι L) := by
  haveI : IsFiniteMeasure (Latest.timeLaw L) := by unfold Latest.timeLaw; infer_instance
  exact measurePreserving_pi (fun _ => Latest.timeLaw L) (fun _ => Latest.timeLaw L)
    (fun _ => reflect_clock_preserves L)

theorem reflect_frozen_mask (p : ℕ) (k : Profile n) (x : Spin n) (u : OpenSlots k → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (α η : ℝ) :
    reflectClocks L u ∈ frozenBlockMask p L α η k (finalSpin (site k) x) x ↔
    u ∈ frozenBlockMask p L α η k x (finalSpin (site k) x) := by
  unfold frozenBlockMask
  simp only [Set.mem_setOf_eq,reflect_feature_mean p k x u hL]
  tauto

#print axioms reflected_state
#print axioms reflect_work
#print axioms reflect_clock_preserves
#print axioms reflect_frozen_mask
end Paper3.PhysicalGlue

