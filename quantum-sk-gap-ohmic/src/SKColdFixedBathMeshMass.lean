module
public import SKColdPeriodizedTailExact
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- Tonelli on physical translates needs no parity, continuity or decay
of the output profile. Those extra regularity hypotheses are needed only
to compare a real pointwise periodization, not its ENNReal mass. -/
theorem centered_tsum_lintegral_unfold {β : ℝ} (hβ : 0<β)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x in centeredPeriod β,∑' k : ℤ,F (x+(k:ℝ)*β)) = ∫⁻ x,F x := by
  have hA : MeasurableSet (centeredPeriod β) := measurableSet_Ico
  have hM (k : ℤ) : AEMeasurable (fun x : ℝ => F (x+(k:ℝ)*β)) (volume.restrict (centeredPeriod β)) :=
    (hf.comp (measurable_id.add_const ((k:ℝ)*β))).aemeasurable
  rw [lintegral_tsum hM]
  calc
    _ = ∑' k : ℤ,∫⁻ x in translateColdSet ((k:ℝ)*β) (centeredPeriod β),F x :=
      tsum_congr (fun k=>translatedColdSet_lintegral ((k:ℝ)*β) hA F)
    _ = ∫⁻ x in ⋃ k : ℤ,translateColdSet ((k:ℝ)*β) (centeredPeriod β),F x :=
      (lintegral_iUnion (fun k : ℤ=>translateColdSet_meas ((k:ℝ)*β) hA)
        (translated_centered_disjoint hβ (subset_refl _)) F).symm
    _ = _ := by rw [translated_centered_cover hβ,Measure.restrict_univ]

def physicalRenewalStep (h : ℝ) (F : ℤ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  F (⌊t/h⌋+1)/ENNReal.ofReal h

theorem physicalRenewalStep_meas (h : ℝ) (F : ℤ→ℝ≥0∞) :
    Measurable (physicalRenewalStep h F) :=
  ((Measurable.of_discrete (f:=fun j : ℤ=>F (j+1))).comp
    (Int.measurable_floor.comp (measurable_id.div_const h))).div_const _

theorem renewal_step_cell {h : ℝ} (hh : 0<h) (j : ℤ) :
    {t : ℝ | ⌊t/h⌋+1=j}= Ico (h*((j:ℝ)-1)) (h*(j:ℝ)) := by
  ext t
  change ⌊t/h⌋+1=j ↔ h*((j:ℝ)-1)≤t ∧ t<h*(j:ℝ)
  rw [show ⌊t/h⌋+1=j ↔ ⌊t/h⌋=j-1 by omega,Int.floor_eq_iff,Int.cast_sub,Int.cast_one,sub_add_cancel]
  constructor
  · rintro ⟨hlo,hhi⟩
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hh).mp hlo,
      by rw [mul_comm]; exact (div_lt_iff₀ hh).mp hhi⟩
  · rintro ⟨hlo,hhi⟩
    exact ⟨(le_div_iff₀ hh).mpr (by rwa [mul_comm]),
      (div_lt_iff₀ hh).mpr (by rwa [mul_comm])⟩

theorem physicalRenewalStep_lintegral {h : ℝ} (hh : 0<h) (F : ℤ→ℝ≥0∞) :
    (∫⁻ t,physicalRenewalStep h F t)=mass F := by
  let A (j : ℤ) := {t : ℝ | ⌊t/h⌋+1=j}
  have hA (j : ℤ) : MeasurableSet (A j) := by
    change MeasurableSet {t : ℝ | ⌊t/h⌋+1=j}
    rw [renewal_step_cell hh j]
    exact measurableSet_Ico
  have hD : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t ht hs
    exact hij (ht.symm.trans hs)
  have hU : (⋃ j : ℤ,A j)=univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨⌊t/h⌋+1,rfl⟩
  have hk (j : ℤ) : (∫⁻ t in A j,physicalRenewalStep h F t)=F j := by
    have hp : ∀ᵐ t ∂volume.restrict (A j), physicalRenewalStep h F t=F j/ENNReal.ofReal h := by
      filter_upwards [ae_restrict_mem (μ:=volume) (hA j)] with t ht
      change ⌊t/h⌋+1=j at ht
      rw [physicalRenewalStep,ht]
    rw [lintegral_congr_ae hp,lintegral_const,Measure.restrict_apply_univ]
    have hvol : volume (A j)=ENNReal.ofReal h := by
      change volume {t : ℝ | ⌊t/h⌋+1=j}=_
      rw [renewal_step_cell hh j,Real.volume_Ico,
        show h*(j:ℝ)-h*((j:ℝ)-1)=h by ring]
    rw [hvol,ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top]
  rw [←Measure.restrict_univ (μ:=volume),←hU,lintegral_iUnion hA hD]
  exact tsum_congr hk

/-- Exact average of all winding images of the closed physical mesh
majorant. The proof unfolds the period inside a step interpolation,
then integrates exactly one cell of width h per lattice coordinate. -/
theorem centered_renewal_winding_lintegral {h β : ℝ} {r : ℕ}
    (hh : 0<h) (hβ : 0<β) (hsc : β=h*r) (F : ℤ→ℝ≥0∞) :
    (∫⁻ t in centeredPeriod β,∑' k : ℤ,F ((⌊t/h⌋+1)+(r:ℤ)*k)/ENNReal.ofReal h) = mass F := by
  have hE (t : ℝ) (k : ℤ) : physicalRenewalStep h F (t+(k:ℝ)*β)=
      F ((⌊t/h⌋+1)+(r:ℤ)*k)/ENNReal.ofReal h := by
    unfold physicalRenewalStep
    have ht : (t+(k:ℝ)*β)/h=t/h+(((r:ℤ)*k:ℤ):ℝ) := by
      rw [hsc]
      push_cast
      field_simp
    rw [ht,Int.floor_add_intCast]
    congr 2
    ring
  simp_rw [←hE]
  exact (centered_tsum_lintegral_unfold hβ (physicalRenewalStep_meas h F)).trans
    (physicalRenewalStep_lintegral hh F)

end SKCold.Winding
end
#print axioms SKCold.Winding.centered_tsum_lintegral_unfold
#print axioms SKCold.Winding.centered_renewal_winding_lintegral
