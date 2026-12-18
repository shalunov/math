module

public import OddUnfrozenCalendar

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenExist

def jumpE (w : Loop) : ℝ := Real.exp (2*(w.2.1:ℝ))

theorem jumpE_meas : Measurable jumpE := by
  exact (((measurable_of_countable fun k : ℕ => (k:ℝ)).comp measurable_snd.fst).const_mul _).exp

theorem jumps_real_meas (n : ℕ) : Measurable (fun w : Paths n => (jumps w:ℝ)) := by
  unfold jumps
  push_cast
  exact (Finset.measurable_sum _ fun i _ => (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_pi_apply i).snd.fst).const_mul _

theorem jumpE_lintegral {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    (∫⁻ w, ENNReal.ofReal (jumpE w) ∂bare L Γ) =
      ENNReal.ofReal (Real.cosh (L*(Γ*Real.exp 1))) := by
  rw [← bare_mass hL (by positivity : 0≤Γ*Real.exp 1)]
  unfold bare
  rw [lintegral_sum_measure,Measure.sum_apply _ MeasurableSet.univ]
  congr 1
  funext k
  rw [lintegral_smul_measure,lintegral_add_measure,Measure.smul_apply,Measure.add_apply,
    lintegral_map ((jumpE_meas).ennreal_ofReal) (encode_meas k false),
    lintegral_map ((jumpE_meas).ennreal_ofReal) (encode_meas k true),
    Measure.map_apply (encode_meas k false) MeasurableSet.univ,
    Measure.map_apply (encode_meas k true) MeasurableSet.univ,Set.preimage_univ,Set.preimage_univ]
  simp only [jumpE,encode,lintegral_const,cube_mass hL,smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem jumpE_integral {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    (∫ w, jumpE w ∂bare L Γ) = Real.cosh (L*(Γ*Real.exp 1)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f:=jumpE) (ae_of_all _ fun w => Real.exp_nonneg _)
      jumpE_meas.aestronglyMeasurable,
    jumpE_lintegral hL hΓ,ENNReal.toReal_ofReal (Real.cosh_pos _).le]

theorem jumps_exp_eq_prod {n : ℕ} (w : Paths n) :
    Real.exp (jumps w:ℝ) = ∏ i, jumpE (w i) := by
  simp only [jumps,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Finset.mul_sum,jumpE,Real.exp_sum]

theorem jumps_exp_integral {n : ℕ} {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    (∫ w : Paths n, Real.exp (jumps w:ℝ) ∂bareN n L Γ) =
      (Real.cosh (L*(Γ*Real.exp 1)))^n := by
  have := Thermo.bare_fin hL hΓ
  simp_rw [jumps_exp_eq_prod]
  unfold bareN
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => jumpE)]
  simp [jumpE_integral hL hΓ]

theorem jumps_exp_int {n : ℕ} {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    Integrable (fun w : Paths n => Real.exp (jumps w:ℝ)) (bareN n L Γ) :=
  Integrable.of_integral_ne_zero ((jumps_exp_integral (n:=n) hL hΓ).trans_ne
    (pow_pos (Real.cosh_pos _) _).ne')

#print axioms jumps_exp_integral

end Paper3.UnfrozenExist
