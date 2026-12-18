module

public import OddUnfrozenJumpMoment
public import UnfrozenTrialAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenExist
open Lap Thermo Cut

variable {n p : ℕ}

def calmSet (n : ℕ) (r : ℝ) : Set (Paths n) := (mobile n r)ᶜ
def calmMass (n p : ℕ) (L Γ r : ℝ) : ℝ :=
  ∫ w in calmSet n r, Lap.weight p L w ∂bareN n L Γ
def calmDensity (n p : ℕ) (L Γ r : ℝ) : Paths n → ℝ :=
  (calmSet n r).indicator (fun w => Lap.weight p L w / calmMass n p L Γ r)
def calmTilt (n p : ℕ) (L Γ r : ℝ) : Measure (Paths n) :=
  (bareN n L Γ).withDensity (fun w => ENNReal.ofReal (calmDensity n p L Γ r w))

theorem calmSet_meas (n : ℕ) (r : ℝ) : MeasurableSet (calmSet n r) :=
  (mobile_meas n r).compl

theorem calmMass_annealed {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (r : ℝ) :
    calmMass n p L Γ r =
      ∫ g : Couplings n p, piece L Γ g (mobile n r)ᶜ ∂disorder n p := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  let μ := (bareN n L Γ).restrict (calmSet n r)
  have h := annealed_fubini μ p hL
  change _ = ∫ g, ∫ w, rewardPair n p L (w,g) ∂μ ∂disorder n p
  rw [← integral_integral_swap (f:=fun w g => rewardPair n p L (w,g)) h]
  exact (integral_congr_ae (.of_forall fun w => cov_half p L w)).symm

theorem calmMass_ge_one (hn : 0<n) {L Γ r : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hr : 0<r) :
    1 ≤ calmMass n p L Γ r := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have h := integral_mono (μ:=(bareN n L Γ).restrict (calmSet n r)) (integrable_const 1)
    ((weight_B n p hL).int _) (fun w => Real.one_le_exp (div_nonneg (cov_bounds p hL w).1 (by norm_num)))
  rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
  exact (static_mass hn hL hΓ hr).trans h

theorem calmDensity_meas {L Γ : ℝ} (hL : 0≤L) (r : ℝ) :
    Measurable (calmDensity n p L Γ r) :=
  ((weight_B n p hL).meas.div_const _).indicator (calmSet_meas n r)

theorem calmDensity_nn (n p : ℕ) (L Γ r : ℝ) (hM : 0<calmMass n p L Γ r)
    (w : Paths n) : 0 ≤ calmDensity n p L Γ r w := by
  unfold calmDensity
  by_cases hw : w ∈ calmSet n r
  · rw [Set.indicator_of_mem hw]
    exact div_nonneg (Real.exp_nonneg _) hM.le
  · rw [Set.indicator_of_notMem hw]

theorem calmTilt_probability {L Γ r : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (hM : 0<calmMass n p L Γ r) : IsProbabilityMeasure (calmTilt n p L Γ r) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hi := (((weight_B n p hL).int (bareN n L Γ)).div_const (calmMass n p L Γ r)).indicator (calmSet_meas n r)
  constructor
  rw [calmTilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (show Integrable (calmDensity n p L Γ r) (bareN n L Γ) from hi)
        (ae_of_all _ (calmDensity_nn n p L Γ r hM))]
  have h : (∫ w, calmDensity n p L Γ r w ∂bareN n L Γ) = 1 := by
    rw [calmDensity,integral_indicator (calmSet_meas n r),integral_div,← calmMass,div_self hM.ne']
  rw [h,ENNReal.ofReal_one]

theorem calmTilt_integral {L Γ r : ℝ} (hL : 0≤L) (hM : 0<calmMass n p L Γ r)
    (F : Paths n → ℝ) :
    (∫ w, F w ∂calmTilt n p L Γ r) = (∫ w in calmSet n r, Lap.weight p L w*F w ∂bareN n L Γ) /
      calmMass n p L Γ r := by
  unfold calmTilt
  rw [integral_withDensity_eq_integral_toReal_smul (calmDensity_meas hL r).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (calmDensity_nn n p L Γ r hM _), smul_eq_mul]
  rw [← integral_div,← integral_indicator (calmSet_meas n r)]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  unfold calmDensity
  dsimp only
  by_cases hw : w ∈ calmSet n r
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw]; ring
  · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem hw,zero_mul]

theorem calmDensity_turn (n p : ℕ) (L Γ r : ℝ) (s : Spin n) (w : Paths n) :
    calmDensity n p L Γ r (turns s w)=calmDensity n p L Γ r w := by
  have hact : active (turns s w)=active w := by simp only [active,turns_clock]
  have he : turns s w ∈ calmSet n r ↔ w ∈ calmSet n r := by
    simp only [calmSet,Set.mem_compl_iff,mobile,Set.mem_ofPred_eq,hact]
  by_cases hw : w ∈ calmSet n r
  · simp only [calmDensity,Set.indicator_of_mem hw,Set.indicator_of_mem (he.mpr hw),weight_turn]
  · have ht : turns s w ∉ calmSet n r := fun h => hw (he.mp h)
    simp only [calmDensity,Set.indicator_of_notMem hw,Set.indicator_of_notMem ht]

theorem calmTilt_turn {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (r : ℝ) (s : Spin n) :
    MeasurePreserving (turns s) (calmTilt n p L Γ r) (calmTilt n p L Γ r) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have := bare_fin hL hΓ
  have ht : MeasurePreserving (turns s) (bareN n L Γ) (bareN n L Γ) :=
    turns_law (flip_preserving L Γ) s
  let D := fun w => ENNReal.ofReal (calmDensity n p L Γ r w)
  have hm : Measurable D := (calmDensity_meas hL r).ennreal_ofReal
  refine ⟨ht.measurable,?_⟩
  ext A hA
  change ((bareN n L Γ).withDensity D).map (turns s) A = ((bareN n L Γ).withDensity D) A
  rw [Measure.map_apply ht.measurable hA,withDensity_apply _ (ht.measurable hA),withDensity_apply _ hA,
    ← lintegral_indicator (ht.measurable hA),← lintegral_indicator hA]
  rw [← ht.lintegral_comp (hm.indicator hA)]
  apply lintegral_congr
  intro w
  by_cases hw : turns s w ∈ A
  · rw [Set.indicator_of_mem (show w ∈ (turns s) ⁻¹' A from hw),Set.indicator_of_mem hw]
    simp only [D,calmDensity_turn]
  · rw [Set.indicator_of_notMem (show w ∉ (turns s) ⁻¹' A from hw),Set.indicator_of_notMem hw]

def jumpCost (L Γ : ℝ) := Paper3.free L (Γ*Real.exp 1)+L^2/4

theorem jumpCost_nn (L Γ : ℝ) : 0≤jumpCost L Γ :=
  add_nonneg (Real.log_nonneg (Real.one_le_cosh _)) (by positivity)

theorem calmTilt_exp_jumps {L Γ r : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (hM : 1≤calmMass n p L Γ r) :
    (∫ w, Real.exp (jumps w:ℝ) ∂calmTilt n p L Γ r) ≤ Real.exp ((n:ℝ)*jumpCost L Γ) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hpos := zero_lt_one.trans_le hM
  have hn (w : Paths n) : 0≤Lap.weight p L w * Real.exp (jumps w:ℝ) := by unfold Lap.weight; positivity
  have hB (w : Paths n) : Lap.weight p L w ≤ Real.exp ((n:ℝ)*L^2/4) := by
    unfold Lap.weight
    apply Real.exp_le_exp.mpr
    linarith [(cov_bounds p hL w).2]
  have hi := (jumps_exp_int (n:=n) hL hΓ).const_mul (Real.exp ((n:ℝ)*L^2/4))
  have hm : Integrable (fun w : Paths n => Lap.weight p L w * Real.exp (jumps w:ℝ)) (bareN n L Γ) := by
    refine hi.mono' (((weight_B n p hL).meas.mul (jumps_real_meas n).exp).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hn w)]
    exact mul_le_mul_of_nonneg_right (hB w) (Real.exp_nonneg _)
  rw [calmTilt_integral hL hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∫ w : Paths n, Real.exp ((n:ℝ)*L^2/4)*Real.exp (jumps w:ℝ) ∂bareN n L Γ := by
      exact (setIntegral_le_integral hm (ae_of_all _ hn)).trans
        (integral_mono hm hi (fun w => mul_le_mul_of_nonneg_right (hB w) (Real.exp_nonneg _)))
    _ = Real.exp ((n:ℝ)*jumpCost L Γ) := by
      rw [integral_const_mul,jumps_exp_integral hL hΓ,jumpCost,Paper3.free,mul_add,Real.exp_add,
        Real.exp_nat_mul,Real.exp_log (Real.cosh_pos _)]
      rw [show (n:ℝ)*L^2/4=(n:ℝ)*(L^2/4) by ring, mul_comm]
    _ ≤ Real.exp ((n:ℝ)*jumpCost L Γ)*calmMass n p L Γ r :=
      le_mul_of_one_le_right (Real.exp_pos _).le hM

theorem calmTilt_exp_jumps_int {L Γ r : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (hM : 1≤calmMass n p L Γ r) :
    Integrable (fun w : Paths n => Real.exp (jumps w:ℝ)) (calmTilt n p L Γ r) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hpos := zero_lt_one.trans_le hM
  unfold calmTilt
  rw [integrable_withDensity_iff_integrable_smul₀' (calmDensity_meas hL r).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (calmDensity_nn n p L Γ r hpos _),smul_eq_mul]
  let B := Real.exp ((n:ℝ)*L^2/4) / calmMass n p L Γ r
  refine ((jumps_exp_int (n:=n) hL hΓ).const_mul B).mono'
    (((calmDensity_meas hL r).mul (jumps_real_meas n).exp).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (calmDensity_nn n p L Γ r hpos w) (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  unfold calmDensity
  by_cases hw : w ∈ calmSet n r
  · rw [Set.indicator_of_mem hw]
    apply div_le_div_of_nonneg_right _ hpos.le
    unfold Lap.weight
    exact Real.exp_le_exp.mpr (by linarith [(cov_bounds p hL w).2])
  · rw [Set.indicator_of_notMem hw]
    unfold B
    positivity

theorem calmTilt_jump_mean {L Γ r : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (hM : 1≤calmMass n p L Γ r) :
    Integrable (fun w : Paths n => (jumps w:ℝ)+1) (calmTilt n p L Γ r) ∧
    (∫ w, (jumps w:ℝ)+1 ∂calmTilt n p L Γ r) ≤ (n:ℝ)*jumpCost L Γ+2 := by
  have := calmTilt_probability hL hΓ (zero_lt_one.trans_le hM)
  have hExp := calmTilt_exp_jumps_int hL hΓ hM
  let A := (n:ℝ)*jumpCost L Γ
  have hi : Integrable (fun w : Paths n => (jumps w:ℝ)) (calmTilt n p L Γ r) := by
    apply hExp.mono' (jumps_real_meas n).aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [Real.add_one_le_exp (jumps w:ℝ)]
  refine ⟨hi.add (integrable_const _),?_⟩
  have hh := integral_mono hi ((integrable_const A).add (hExp.const_mul (Real.exp (-A)))) (fun w => by
    change (jumps w:ℝ) ≤ A+Real.exp (-A)*Real.exp (jumps w:ℝ)
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-A+(jumps w:ℝ))])
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const A) (hExp.const_mul (Real.exp (-A))),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hh
  have hb := mul_le_mul_of_nonneg_left (calmTilt_exp_jumps hL hΓ hM) (Real.exp_nonneg (-A))
  change _ ≤ Real.exp (-A)*Real.exp A at hb
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hb
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  change _ ≤ A+2
  linarith

#print axioms calmTilt_turn
#print axioms calmTilt_jump_mean

end Paper3.UnfrozenExist
