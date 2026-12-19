module

public import UnfrozenLaw
public import PowerLoss

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 500000

theorem linear_row_lower {L : ℝ} (hL : 0<L) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (t : ℝ) :
    (L/2)*mprob L ν t ≤ ∫ s, rprob L ν s t ∂clockMeasure L := by
  let μ := clockMeasure L
  let F : ℝ × Paper3.Loop → ℝ := fun z => rowbit L z.2 z.1 t
  have hfm : Measurable F := (rowbit_meas L).comp (f := fun z : ℝ × Paper3.Loop => (z.2, z.1, t)) (measurable_snd.prodMk
    (measurable_fst.prodMk measurable_const))
  have hi : Integrable F (μ.prod ν) := integrable_bit_general hfm (fun z=>rowbit_bounds _ _ _ _)
  have he : (∫ s, rprob L ν s t ∂μ) =
      ∫ w, (L-minorOcc L (Icc 0 L) w)*mbit L w t ∂ν := by
    change (∫ s, ∫ w, F (s,w) ∂ν ∂μ) = _
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [] with w
    have hb : Integrable (mbit L w) μ := integrable_bit_general
      ((mbit_meas L).comp (f := fun s : ℝ => (w, s)) (measurable_const.prodMk measurable_id)) (fun s=>mbit_bounds _ _ _)
    change (∫ s,(1-mbit L w s)*mbit L w t ∂μ) = _
    rw [integral_mul_const,integral_sub (integrable_const _) hb,integral_const,smul_eq_mul,mul_one,
      clock_length hL.le]
    rfl
  rw [he]
  have hm : Integrable (fun w=>mbit L w t) ν := integrable_bit_general
    ((mbit_meas L).comp (f := fun w : Paper3.Loop => (w, t)) (measurable_id.prodMk measurable_const)) (fun _=>mbit_bounds _ _ _)
  have hn : Integrable (fun w=>(L-minorOcc L (Icc 0 L) w)*mbit L w t) ν := by
    have hmin : Measurable (minorOcc L (Icc 0 L)) := by
      have hh : Measurable (occFold (Icc 0 L)) := (occ_meas _ _).min (occ_meas _ _)
      rw [show minorOcc L (Icc 0 L) = occFold (Icc 0 L) from funext minorOcc_full]
      exact hh
    apply Integrable.of_bound (C:=L) ((measurable_const.sub hmin).mul
      ((mbit_meas L).comp (f := fun w : Paper3.Loop => (w, t)) (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    have hb := occFold_bounds (L:=L) (C:=Icc 0 L) Subset.rfl w
    have hx : volume.real (Icc (0:ℝ) L)=L := by simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le]
    rw [hx] at hb
    change ‖(L-minorOcc L (Icc 0 L) w)*mbit L w t‖ ≤ L
    rw [minorOcc_full,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by linarith [hb.2]) (mbit_bounds _ _ _).1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (mbit_bounds L w t).2)
      (show 0≤L-occFold (Icc 0 L) w by linarith [hb.2]),hb.1]
  unfold mprob
  rw [← integral_const_mul]
  apply integral_mono (hm.const_mul _) hn
  intro w
  apply mul_le_mul_of_nonneg_right _ (mbit_bounds _ _ _).1
  rw [minorOcc_full]
  have hb := (occFold_bounds (L:=L) (C:=Icc 0 L) Subset.rfl w).2
  have hx : volume.real (Icc (0:ℝ) L)=L := by simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le]
  rw [hx] at hb
  linarith

theorem powerLoss_nonneg {p : ℕ} {d : ℝ} (hd : 0≤d) (hd' : d≤1/2) :
    0≤powerLoss p d := by
  unfold powerLoss
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

theorem powerLoss_le_one {p : ℕ} {d : ℝ} (hd : d≤1/2) :
    powerLoss p d≤1 := by unfold powerLoss; exact sub_le_self _ (pow_nonneg (by linarith) _)

end Paper3.UnfrozenUpper
