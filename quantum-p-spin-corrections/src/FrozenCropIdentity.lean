module

public import FrozenWarmSup
public import ColdFeaturePhysics
public import PhysicalShorterCrop

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper
variable {n : ℕ}

theorem integrated_feature_eq (p : ℕ) (L : ℝ) (w : Paper3.Paths n) :
    OpenGlue.bareFeatureMean p L w=FrozenUpper.meanFeature p L w := by
  unfold OpenGlue.bareFeatureMean FrozenUpper.meanFeature
  congr 1
  unfold Paper3.occupation
  simp_rw [← integral_smul_const]
  rw [← integral_finsetSum _ (fun x _ => (Paper3.occupation_integrable L w x).smul_const (FrozenUpper.physical_feature p x))]
  congr 1
  funext t
  simp [ite_smul]

def empiricalLoop (w : Paper3.Paths n) : Measure Paper3.Loop :=
  ENNReal.ofReal (n:ℝ)⁻¹ • ∑ i : Fin n, Measure.dirac (w i)

instance [hn : NeZero n] (w : Paper3.Paths n) : IsProbabilityMeasure (empiricalLoop w) := by
  constructor
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn.out
  unfold empiricalLoop
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_one,smul_eq_mul]
  rw [ENNReal.ofReal_inv_of_pos hn0,ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.out) (ENNReal.natCast_ne_top n)

theorem empiricalLoop_integral (w : Paper3.Paths n) {g : Paper3.Loop → ℝ}
    (hg : Measurable g) :
    (∫ ω,g ω ∂empiricalLoop w) = (∑ i,g (w i))/(n:ℝ) := by
  unfold empiricalLoop
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),smul_eq_mul,
    integral_finsetSum_measure]
  · simp_rw [integral_dirac' _ _ hg.stronglyMeasurable]
    ring
  · intro i _
    exact integrable_dirac (by simp : ‖g (w i)‖ₑ < ∞)

theorem empirical_act (w : Paper3.Paths n) :
    actProb (empiricalLoop w) = (Paper3.Cut.active w:ℝ)/(n:ℝ) := by
  rw [actProb,empiricalLoop_integral w activeLoop_meas]
  congr 1
  unfold Paper3.Cut.active activeLoop
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (w i).2.1=0
  · simp [h]
  · simp [h,Nat.pos_of_ne_zero h]

theorem empirical_pair (w : Paper3.Paths n) (z : ℝ×ℝ) :
    (∫ ω, Paper3.Thermo.pair ω z ∂empiricalLoop w) = Paper3.Thermo.q w z :=
  empiricalLoop_integral w (Paper3.Thermo.pair_meas.comp (f := fun w : Paper3.Loop => (w, z)) (measurable_id.prodMk measurable_const))

/-- The exact shorter-circle trace from physical gluing uses precisely the
    empirical activity and S/L^2 cutoffs in the printed fractional estimate. -/
theorem crop_is_empirical (hn : 0<n) (p : ℕ) {L d e : ℝ} (hL : 0<L) (hd : d≤1/2)
    (w : Paper3.Paths n) :
    w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e ↔
      actProb (empiricalLoop w)≤d ∧ warmDefect L p (empiricalLoop w)≤L^2*e := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hact : (Paper3.Cut.active w:ℝ) ≤ (n:ℝ)*d ↔ actProb (empiricalLoop w)≤d := by
    rw [empirical_act,div_le_iff₀ hn0,mul_comm d]
  have heq (ha : actProb (empiricalLoop w)≤d) :
      warmDefect L p (empiricalLoop w) = L^2*(1-‖Paper3.OpenGlue.bareFeatureMean p L w‖^2) := by
    rw [warmDefect_physical hL p (empiricalLoop w) (ha.trans hd),integrated_feature_eq,
      FrozenUpper.physical_feature_defect hn p hL]
    simp_rw [empirical_pair]
  have hL2 : 0<L^2 := sq_pos_of_pos hL
  change ((Paper3.Cut.active w:ℝ) ≤ (n:ℝ)*d ∧ 1-‖Paper3.OpenGlue.bareFeatureMean p L w‖^2≤e) ↔ _
  rw [hact]
  constructor
  · intro ⟨ha,hE⟩
    rw [heq ha]
    exact ⟨ha,mul_le_mul_of_nonneg_left hE hL2.le⟩
  · intro ⟨ha,hE⟩
    rw [heq ha] at hE
    exact ⟨ha,le_of_mul_le_mul_left hE hL2⟩

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.crop_is_empirical
