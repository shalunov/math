module

public import SKFockCoupling

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal
open Filter

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def ladderSize (Ω : L → ℝ) (j : L) (R : ℝ) : ℝ :=
  Real.sqrt (1 / (4 * Ω j * R) + 1 / R^2)

theorem realLadderNorms (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (j : L) (u : Fock L) :
    ‖createOn Ω hΩ j (freeIntoDomain Ω hΩ R hR u)‖ ≤ ladderSize Ω j R * ‖u‖ ∧
    ‖destroyOn Ω hΩ j (freeIntoDomain Ω hΩ R hR u)‖ ≤ ladderSize Ω j R * ‖u‖ := by
  let v := freeIntoDomain Ω hΩ R hR u
  have hv : ((v : Fock L) : Index L → ℝ) = freeMultiply Ω R u := by
    funext q
    exact freeResolvent_at Ω hΩ R hR u q
  let h := free_resolvent_mode_domain Ω hΩ R hR j u
  have hc : createOn Ω hΩ j v = creator j (freeMultiply Ω R u) h :=
    lp.ext (congrArg (raise j) hv)
  have hd : destroyOn Ω hΩ j v = annihilator j (freeMultiply Ω R u) h :=
    lp.ext (congrArg (lower j) hv)
  change ‖createOn Ω hΩ j v‖ ≤ _ ∧ ‖destroyOn Ω hΩ j v‖ ≤ _
  rw [hc, hd]
  have hΩj := hΩ j
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by unfold ladderSize; positivity)).mp
    rw [mul_pow, ladderSize, Real.sq_sqrt (by positivity)]
    exact creator_free_resolvent_norm_sq Ω hΩ R hR j u
  · apply (sq_le_sq₀ (norm_nonneg _) (by unfold ladderSize; positivity)).mp
    rw [mul_pow, ladderSize, Real.sq_sqrt (by positivity)]
    exact annihilator_free_resolvent_norm_sq Ω hΩ R hR j u

noncomputable def relativeSize (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (R : ℝ) : ℝ :=
  |Γ| / R + ∑ j, |g j| * (2 * ladderSize Ω j R)

omit [DecidableEq L] in
theorem relativeSize_nonneg (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) {R : ℝ} (hR : 0 < R) :
    0 ≤ relativeSize Ω Γ g R := by
  unfold relativeSize ladderSize
  positivity

theorem perturbation_free_norm (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (hR : 0 < R) (u : Fock L) :
    ‖perturbation Ω hΩ Γ g (freeIntoDomain Ω hΩ R hR u)‖ ≤ relativeSize Ω Γ g R * ‖u‖ := by
  let v := freeIntoDomain Ω hΩ R hR u
  have hv : ‖(v : Fock L)‖ ≤ (1 / R) * ‖u‖ := by
    change ‖freeResolvent Ω hΩ R hR u‖ ≤ _
    exact diagonalVector_norm_le _ _ (by positivity) (free_coeff_bound Ω hΩ R hR) u
  have hX : ‖(-Γ) • spinXLinear (v : Fock L)‖ ≤ (|Γ| / R) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, show ‖spinXLinear (v : Fock L)‖ = ‖(v : Fock L)‖
      from spinFlipVector_norm _]
    calc
      _ ≤ |Γ| * ((1 / R) * ‖u‖) := mul_le_mul_of_nonneg_left hv (abs_nonneg Γ)
      _ = _ := by ring
  have hmode (j : L) :
      ‖g j • spinZ (createOn Ω hΩ j v + destroyOn Ω hΩ j v)‖ ≤
        (|g j| * (2 * ladderSize Ω j R)) * ‖u‖ := by
    obtain ⟨ha, hb⟩ := realLadderNorms Ω hΩ R hR j u
    change ‖createOn Ω hΩ j v‖ ≤ _ at ha
    change ‖destroyOn Ω hΩ j v‖ ≤ _ at hb
    rw [norm_smul, Real.norm_eq_abs]
    have hz : ‖spinZ (createOn Ω hΩ j v + destroyOn Ω hΩ j v)‖ ≤
        ‖createOn Ω hΩ j v + destroyOn Ω hΩ j v‖ := by
      let w := createOn Ω hΩ j v + destroyOn Ω hΩ j v
      change ‖diagonalVector spinSign 1 (fun q => (spinSign_abs q).le) w‖ ≤ ‖w‖
      exact (one_mul ‖w‖) ▸ diagonalVector_norm_le spinSign 1 zero_le_one _ w
    have h := hz.trans (norm_add_le _ _)
    calc
      _ ≤ |g j| * (‖createOn Ω hΩ j v‖ + ‖destroyOn Ω hΩ j v‖) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) (abs_nonneg (g j))]
  change ‖perturbation Ω hΩ Γ g v‖ ≤ _
  simp only [perturbation, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe]
  calc
    _ ≤ ‖(-Γ) • spinXLinear (v : Fock L)‖ +
        ∑ j, ‖g j • spinZ (createOn Ω hΩ j v + destroyOn Ω hΩ j v)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (|Γ| / R) * ‖u‖ + ∑ j, (|g j| * (2 * ladderSize Ω j R)) * ‖u‖ :=
      add_le_add hX (Finset.sum_le_sum fun j _ => hmode j)
    _ = _ := by rw [relativeSize, add_mul, Finset.sum_mul]

omit [DecidableEq L] in
theorem relativeSize_tendsto (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    Tendsto (relativeSize Ω Γ g) atTop (nhds 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have ha : Tendsto (fun R : ℝ => |Γ| / R) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul |Γ|
  have hsq : Tendsto (fun R : ℝ => 1 / R^2) atTop (nhds 0) := by
    simpa only [one_div, pow_two, mul_inv_rev, mul_zero] using hi.mul hi
  have hb (j : L) : Tendsto (fun R : ℝ => ladderSize Ω j R) atTop (nhds 0) := by
    have h : Tendsto (fun R : ℝ => 1 / (4 * Ω j * R)) atTop (nhds 0) := by
      simpa only [one_div, mul_inv_rev, mul_comm, mul_zero, zero_mul] using hi.const_mul (4 * Ω j)⁻¹
    have hh : Tendsto (fun R : ℝ => 1 / (4 * Ω j * R) + 1 / R^2) atTop (nhds 0) := by
      simpa only [add_zero] using h.add hsq
    have hd := Real.continuous_sqrt.continuousAt.tendsto.comp hh
    change Tendsto (ladderSize Ω j) atTop (nhds (Real.sqrt 0)) at hd
    simpa only [Real.sqrt_zero] using hd
  have hc := tendsto_finsetSum (f := fun j (R : ℝ) => |g j| * (2 * ladderSize Ω j R))
    (a := fun _ => (0 : ℝ)) (x := atTop) Finset.univ (fun j _ => by
      simpa only [mul_zero] using ((hb j).const_mul 2).const_mul |g j|)
  change Tendsto (fun R => |Γ| / R + ∑ j, |g j| * (2 * ladderSize Ω j R)) atTop (nhds 0)
  simpa only [Finset.sum_const_zero, add_zero] using ha.add hc

omit [DecidableEq L] in
theorem exists_real_small_shift (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    ∃ R : ℝ, 0 < R ∧ relativeSize Ω Γ g R < 1 := by
  exact ((eventually_gt_atTop (0 : ℝ)).and
    ((relativeSize_tendsto Ω Γ g).eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))).exists

noncomputable def relativeMap (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (hR : 0 < R) : Fock L →L[ℝ] Fock L :=
  ((perturbation Ω hΩ Γ g).comp (freeIntoDomain Ω hΩ R hR)).mkContinuous
    (relativeSize Ω Γ g R) (perturbation_free_norm Ω hΩ Γ g R hR)

@[simp] theorem relativeMap_apply (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (hR : 0 < R) (x : Fock L) :
    relativeMap Ω hΩ Γ g R hR x = perturbation Ω hΩ Γ g (freeIntoDomain Ω hΩ R hR x) := rfl

theorem relativeMap_norm (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (hR : 0 < R) : ‖relativeMap Ω hΩ Γ g R hR‖ ≤ relativeSize Ω Γ g R :=
  LinearMap.mkContinuous_norm_le _ (relativeSize_nonneg Ω Γ g hR)
    (perturbation_free_norm Ω hΩ Γ g R hR)

end SKFock

#print axioms SKFock.realLadderNorms
#print axioms SKFock.perturbation_free_norm
#print axioms SKFock.exists_real_small_shift
#print axioms SKFock.relativeMap_norm
