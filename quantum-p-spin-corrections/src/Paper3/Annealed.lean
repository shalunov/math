module

public import Paper3.FeynmanKac
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}
abbrev Paths (n : ℕ) := Fin n → Loop
def pathTrace (μ : Measure (Paths n)) (L : ℝ) (g : Couplings n p) :=
  ∫ ω, Real.exp (action L g ω) ∂μ

def rewardPair (n p : ℕ) (L : ℝ) (z : Paths n × Couplings n p) :=
  Real.exp (action L z.2 z.1)
theorem joint_exp (n p : ℕ) (L : ℝ) : Measurable (rewardPair n p L) := by
  have hm : Measurable (fun z : (Paths n × Couplings n p) × ℝ =>
      U z.1.2 (state z.1.1 z.2)) := by
    have hs : Measurable (fun z : (Paths n × Couplings n p) × ℝ => state z.1.1 z.2) :=
      measurable_state.comp (f := fun z : (Paths n × Couplings n p) × ℝ => (z.1.1, z.2)) (measurable_fst.fst.prodMk measurable_snd)
    unfold U
    apply Finset.measurable_sum
    intro w _
    exact ((measurable_of_countable (fun x : Spin n => coeff x w)).comp hs).mul
      measurable_fst.snd.eval
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable.exp

theorem annealed_leaf (p : ℕ) (L : ℝ) (ω : Paths n) :
    (∫ g, Real.exp (action L g ω) ∂disorder n p) =
    Real.exp ((n:ℝ)/4 * ∑ x, ∑ y, occupation L ω x * occupation L ω y * overlap x y ^ p) := by
  simpa using action_laplace L 1 ω p

theorem annealed_fubini (μ : Measure (Paths n)) [IsFiniteMeasure μ]
    (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (rewardPair n p L) (μ.prod (disorder n p)) := by
  have hm := (joint_exp n p L).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro ω
    apply Integrable.of_integral_ne_zero
    change (∫ g, Real.exp (action L g ω) ∂disorder n p) ≠ 0
    rw [annealed_leaf]; exact (Real.exp_pos _).ne'
  · apply Integrable.of_bound hm.norm.integral_prod_right'.aestronglyMeasurable
      (Real.exp ((n:ℝ)/4 * L^2))
    apply ae_of_all
    intro ω
    simp only [rewardPair,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
    simpa using action_laplace_bound hL 1 ω p

theorem annealed_restricted (μ : Measure (Paths n)) [IsFiniteMeasure μ]
    (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ g, pathTrace μ L g ∂disorder n p) =
    ∫ ω, Real.exp ((n:ℝ)/4 * ∑ x, ∑ y,
      occupation L ω x * occupation L ω y * overlap x y ^ p) ∂μ := by
  have hi := annealed_fubini μ p hL
  exact (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans
    (integral_congr_ae (ae_of_all _ (annealed_leaf p L))))

theorem annealed_bound (μ : Measure (Paths n)) [IsFiniteMeasure μ]
    (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ g, pathTrace μ L g ∂disorder n p) ≤ μ.real Set.univ * Real.exp ((n:ℝ)/4 * L^2) := by
  have hi := annealed_fubini μ p hL
  refine le_of_eq_of_le ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi)) ?_
  rw [← smul_eq_mul,← integral_const]
  apply integral_mono hi.integral_prod_left (integrable_const _)
  intro ω
  simpa [rewardPair] using action_laplace_bound hL 1 ω p

theorem Z_annealed (n p : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Integrable (Z L Γ) (disorder n p) ∧
    (∫ g, Z L Γ g ∂disorder n p) ≤ Real.exp (n*(free L Γ + L^2/4)) := by
  have : IsFiniteMeasure (bareN n L Γ) :=
    ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have he : (Z L Γ : Couplings n p → ℝ) = pathTrace (bareN n L Γ) L :=
    funext fun g => feynman_kac g hL hΓ
  rw [he]
  refine ⟨(annealed_fubini _ _ hL).integral_prod_right,(annealed_bound _ _ hL).trans_eq ?_⟩
  rw [Measure.real,bareN_mass _ hL hΓ,ENNReal.toReal_ofReal (pow_nonneg (Real.cosh_pos _).le _),
    mul_add,Real.exp_add,Real.exp_nat_mul,free,Real.exp_log (Real.cosh_pos _)]
  ring_nf

theorem pressure_upper (hn : 0 < n) (p : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    pressure n p L Γ ≤ free L Γ + L^2/4 := by
  let C := (n:ℝ)*(free L Γ + L^2/4)
  obtain ⟨hi,hb⟩ := Z_annealed n p hL hΓ
  have hpoint (g : Couplings n p) : Real.log (Z L Γ g) + (1-C) ≤ Z L Γ g / Real.exp C := by
    have h := Real.add_one_le_exp (Real.log (Z L Γ g) - C)
    rw [Real.exp_sub,Real.exp_log (Z_pos _ _ _)] at h
    linarith
  have hp := integral_mono ((log_integrable n p L Γ).add (integrable_const (1-C)))
    (hi.div_const _) hpoint
  simp only [Pi.add_apply] at hp
  rw [integral_add (log_integrable n p L Γ) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_div] at hp
  have h := hp.trans ((div_le_one (Real.exp_pos C)).mpr hb)
  unfold pressure
  rw [div_le_iff₀ (by positivity)]
  unfold C at h; linarith

theorem pressure_bounded (p : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    BddAbove (Set.range (fun n => pressure n p L Γ)) ∧
    BddBelow (Set.range (fun n => pressure n p L Γ)) := by
  constructor
  · refine ⟨max 0 (free L Γ + L^2/4),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n=0
    · simp [hn,pressure]
    exact le_max_of_le_right (pressure_upper (by omega : 0 < n) p hL hΓ)
  · refine ⟨min 0 (free L Γ),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n=0
    · simp [hn,pressure]
    exact min_le_of_right_le (pressure_free_lower (by omega : 0 < n) p hL hΓ)
end Paper3
