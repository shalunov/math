module
public import SKWickIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def samplePressure (Γ β l a : ℝ) (g : Sample n) (K : Kern) :=
  Real.log (volumeZ Γ β l a K g) / n

def quenched (n : ℕ) (Γ β l a : ℝ) (K : Kern) :=
  ∫ g, samplePressure Γ β l a g K ∂disorder n

def correctedPressure (n : ℕ) (Γ β l : ℝ) := quenched n Γ β l (-(l^2*β^2/4))
def physicalPressure (n : ℕ) (Γ β : ℝ) := quenched n Γ β 1 0

theorem size_integrable (n : ℕ) : Integrable (fun g => sizeD (energy g)) (disorder n) := by
  unfold sizeD energy
  exact integrable_finsetSum _ fun x _ =>
    ((integrable_finsetSum _ fun p _ =>
      ((ltwo p).integrable (by norm_num)).mul_const (bond x p)).const_mul _).abs

theorem log_volume_bound (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (K : Kern) (g : Sample n) :
    |Real.log (volumeZ Γ β l a K g)| ≤ |l| * (β*sizeD (energy g)) + n * (‖K‖ + |a|) := by
  let B := |l| * (β*sizeD (energy g)) + n * (‖K‖ + |a|)
  have := free_prob hg hb n
  have b := weight_int hg hb l a K g
  have m := volume_pos hg hb l a K g
  rw [abs_le,Real.le_log_iff_exp_le m,Real.log_le_iff_le_exp m]
  have r (v : ℝ) : (∫ _ : History n, Real.exp v ∂freeLoops n Γ β) = Real.exp v := by simp
  exact ⟨(r (-B)).symm.trans_le (integral_mono (integrable_const _) b fun p =>
      Real.exp_le_exp.mpr (abs_le.mp (exponent_bound hb l a K g p)).1),
    (integral_mono b (integrable_const _) (fun p =>
      Real.exp_le_exp.mpr (abs_le.mp (exponent_bound hb l a K g p)).2)).trans_eq (r B)⟩

theorem log_volume_int (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) (K : Kern) :
    Integrable (fun g => Real.log (volumeZ Γ β l a K g)) (disorder n) :=
  (((size_integrable n).const_mul β).const_mul |l| |>.add
    (integrable_const (n * (‖K‖ + |a|)))).mono'
      (volume_meas hg hb n l a K).log.aestronglyMeasurable
      (Eventually.of_forall fun g => by rw [Real.norm_eq_abs];exact log_volume_bound hg hb l a K g)

theorem pressure_int (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) (K : Kern) :
    Integrable (fun g => samplePressure Γ β l a g K) (disorder n) :=
  (log_volume_int hg hb n l a K).div_const _

theorem compare_log (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) {K J : Kern}
    {g h : Sample n} {B : ℝ}
    (u : ∀ p : History n, l*Gaction β g p + n * markTerm β a K p ≤
      B + (l*Gaction β h p + n * markTerm β a J p)) :
    Real.log (volumeZ Γ β l a K g) ≤ B + Real.log (volumeZ Γ β l a J h) := by
  rw [Real.log_le_iff_le_exp (volume_pos hg hb ..),Real.exp_add,
    Real.exp_log (volume_pos hg hb ..),volumeZ,volumeZ,← integral_const_mul]
  apply integral_mono (weight_int hg hb ..) ((weight_int hg hb ..).const_mul _)
  intro p
  change pathWeight β l a K g p ≤ Real.exp B * pathWeight β l a J h p
  rw [pathWeight,pathWeight,← Real.exp_add]
  exact Real.exp_le_exp.mpr (u p)

theorem pressure_mark_le (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ)
    (g : Sample n) (K J : Kern) :
    samplePressure Γ β l a g K - samplePressure Γ β l a g J ≤ ‖K-J‖ := by
  rw [samplePressure,samplePressure,← sub_div,div_le_iff₀ (by positivity : (0:ℝ) < n),
    sub_le_iff_le_add]
  apply compare_log hg hb
  intro p
  have e := (le_abs_self _).trans ((abs_real_inner_le_norm (K-J) (Qblock β p)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p)))
  rw [inner_sub_left] at e
  unfold markTerm
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)]

theorem quenched_lip (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) :
    LipschitzWith 1 (quenched n Γ β l a) := by
  have e (K J : Kern) : quenched n Γ β l a K - quenched n Γ β l a J ≤ ‖K-J‖ := by
    unfold quenched
    rw [← integral_sub (pressure_int hg hb ..) (pressure_int hg hb ..)]
    exact (integral_mono ((pressure_int hg hb ..).sub (pressure_int hg hb ..))
      (integrable_const _) (fun g => pressure_mark_le hn hg hb l a g K J)).trans_eq (by simp)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro K J
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le',neg_sub]
  exact ⟨e K J,(e J K).trans_eq (norm_sub_rev J K)⟩

-- REPORTS
end SK
end
end
#check SK.size_integrable
#print axioms SK.size_integrable
#check SK.log_volume_bound
#print axioms SK.log_volume_bound
#check SK.log_volume_int
#print axioms SK.log_volume_int
#check SK.pressure_int
#print axioms SK.pressure_int
#check SK.compare_log
#print axioms SK.compare_log
#check SK.pressure_mark_le
#print axioms SK.pressure_mark_le
#check SK.quenched_lip
#print axioms SK.quenched_lip
