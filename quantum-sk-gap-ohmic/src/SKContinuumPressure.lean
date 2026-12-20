module
public import SKFreeTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def markTerm (β a : ℝ) (K : Kern) (p : History n) :=
  inner ℝ K (Qblock β p) + a * ‖Qblock β p‖^2

def pathWeight (β l a : ℝ) (K : Kern) (g : Sample n) (p : History n) :=
  Real.exp (l * Gaction β g p + n * markTerm β a K p)

def volumeZ (Γ β l a : ℝ) (K : Kern) (g : Sample n) :=
  ∫ p, pathWeight β l a K g p ∂freeLoops n Γ β

def markedZ (Γ β : ℝ) (K : Kern) (g : Sample n) := volumeZ Γ β 1 0 K g
def markedW (Γ β l : ℝ) (K : Kern) (g : Sample n) :=
  volumeZ Γ β l (-(l^2 * β^2 / 4)) K g

theorem free_prob (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) : IsProbabilityMeasure (freeLoops n Γ β) :=
  gibbs_probability 0 hg hb.le

theorem mark_meas (n : ℕ) (β a : ℝ) (K : Kern) : Measurable (markTerm (n := n) β a K) :=
  (test_meas _ _ _).add (measurable_const.mul (quad_meas _ _))

theorem mark_bound (β a : ℝ) (K : Kern) (p : History n) :
    |markTerm β a K p| ≤ ‖K‖ + |a| := by
  have b : ‖Qblock β p‖ ≤ 1 := cross_unit β p p
  apply (abs_add_le ..).trans
  exact add_le_add ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) b)) (by
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖Qblock β p‖)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) b))

theorem weight_joint (n : ℕ) (β l a : ℝ) (K : Kern) :
    Measurable (Function.uncurry (pathWeight (n := n) β l a K)) :=
  ((measurable_const.mul (G_joint β n)).add
    (measurable_const.mul ((mark_meas n β a K).comp measurable_snd))).exp

theorem exponent_bound (hb : 0 < β) (l a : ℝ) (K : Kern) (g : Sample n) (p : History n) :
    |l * Gaction β g p + n * markTerm β a K p| ≤
      |l| * (β * sizeD (energy g)) + n * (‖K‖+|a|) := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact add_le_add (mul_le_mul_of_nonneg_left (G_bound hb g p) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mark_bound ..) (Nat.cast_nonneg _))

theorem weight_int (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (K : Kern) (g : Sample n) :
    Integrable (pathWeight β l a K g) (freeLoops n Γ β) := by
  have := free_prob hg hb n
  apply Integrable.of_bound (f := pathWeight β l a K g)
    (((weight_joint n β l a K).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Real.exp (|l| * (β * sizeD (energy g)) + n * (‖K‖+|a|)))
  filter_upwards with p
  rw [pathWeight,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (exponent_bound hb l a K g p))

theorem volume_pos (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (K : Kern) (g : Sample n) :
    0 < volumeZ Γ β l a K g := by
  have := free_prob hg hb n
  apply (integral_pos_iff_support_of_nonneg_ae _ (weight_int hg hb l a K g)).mpr
  · rw [show Function.support (pathWeight β l a K g) = Set.univ from Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne'),measure_univ];exact zero_lt_one
  exact Eventually.of_forall fun _ => (Real.exp_pos _).le

theorem volume_meas (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) (K : Kern) :
    Measurable (volumeZ (n := n) Γ β l a K) := by
  have := free_prob hg hb n
  exact (weight_joint n β l a K).stronglyMeasurable.integral_prod_right.measurable

theorem marked_zero (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) :
    markedZ Γ β 0 g = partition (basis (energy g) Γ) β / (2*Real.cosh (β*Γ))^n := by
  have := free_prob hg hb n
  have e := congrArg (fun m => ∫ _ : History n, (1:ℝ) ∂m) (physical_tilt hg hb g)
  have := gibbs_probability (energy g) hg hb.le
  have a := div_pos (partition_pos (basis (energy g) Γ) β)
    (partition_pos (basis (0 : Cube n → ℝ) Γ) β)
  rw [integral_withDensity_eq_integral_toReal_smul (expG_meas β g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_smul_measure,
    ENNReal.toReal_ofReal a.le,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one,
    free_partition] at e
  simpa [markedZ,volumeZ,pathWeight,markTerm,expG,ENNReal.toReal_ofReal (Real.exp_pos _).le] using e

-- REPORTS
end SK
end
end
#check SK.free_prob
#print axioms SK.free_prob
#check SK.mark_meas
#print axioms SK.mark_meas
#check SK.mark_bound
#print axioms SK.mark_bound
#check SK.weight_joint
#print axioms SK.weight_joint
#check SK.exponent_bound
#print axioms SK.exponent_bound
#check SK.weight_int
#print axioms SK.weight_int
#check SK.volume_pos
#print axioms SK.volume_pos
#check SK.volume_meas
#print axioms SK.volume_meas
#check SK.marked_zero
#print axioms SK.marked_zero
