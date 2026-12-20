module
public import SKPressureShape
public import SKCenterCriterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def shiftedMark (a : ℝ) (K D : Kern) := K + (2*a) • D

def touched (Γ β l b a : ℝ) (K D : Kern) (g : Sample n) :=
  Real.exp (-(n*a*‖D‖^2)) * volumeZ Γ β l (b-a) (shiftedMark a K D) g

theorem square_completion (β l b a : ℝ) (K D : Kern) (g : Sample n) (p : History n) :
    Real.exp (-(n*a*‖D‖^2)) * pathWeight β l (b-a) (shiftedMark a K D) g p =
      pathWeight β l b K g p * Real.exp (-(n*a*‖D-Qblock β p‖^2)) := by
  rw [pathWeight,pathWeight,← Real.exp_add,← Real.exp_add,markTerm,markTerm,
    shiftedMark,inner_add_left,real_inner_smul_left,norm_sub_sq_real]
  congr 1;ring

theorem continuum_lower (hg : 0 ≤ Γ) (hb : 0 < β) (l b : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (K D : Kern) (g : Sample n) : touched Γ β l b a K D g ≤ volumeZ Γ β l b K g := by
  rw [touched,volumeZ,volumeZ,← integral_const_mul]
  apply integral_mono ((weight_int hg hb ..).const_mul _) (weight_int hg hb ..)
  intro p
  change Real.exp _ * pathWeight _ _ _ _ _ _ ≤ _
  rw [square_completion]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

theorem continuum_cover (hg : 0 ≤ Γ) (hb : 0 < β) (l b : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (K : Kern) (g : Sample n) {ι : Type} [Fintype ι] (D : ι → Kern)
    {S : Set (History n)} (hS : MeasurableSet S) {δ : ℝ} (net : ∀ p ∈ S, ∃ i, ‖D i-Qblock β p‖^2 ≤ δ) :
    (∫ p in S, pathWeight β l b K g p ∂freeLoops n Γ β) ≤
      Real.exp (n*a*δ) * ∑ i, touched Γ β l b a K (D i) g := by
  let u (i : ι) (p : History n) := Real.exp (-(n*a*‖D i‖^2)) *
    pathWeight β l (b-a) (shiftedMark a K (D i)) g p
  have hi (i : ι) : Integrable (u i) (freeLoops n Γ β) := (weight_int hg hb ..).const_mul _
  have w (i : ι) (p : History n) : 0 ≤ u i p :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have e (i : ι) : touched Γ β l b a K (D i) g = ∫ p, u i p ∂freeLoops n Γ β :=
    (integral_const_mul ..).symm
  have i := (integrable_finsetSum Finset.univ (fun j _ => hi j)).const_mul (Real.exp (n*a*δ))
  simp_rw [e]
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := S) i (Eventually.of_forall fun p =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => w j p)))
  apply integral_mono_ae (weight_int hg hb l b K g).integrableOn i.integrableOn
  filter_upwards [ae_restrict_mem hS] with p hp
  obtain ⟨j,hj⟩ := net p hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k => u k p) (fun k _ => w k p) (Finset.mem_univ j)) (Real.exp_pos _).le)
  unfold u
  rw [square_completion,mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by
    rw [← sub_eq_add_neg];exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hj (by positivity))))

theorem physical_contact_lower (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) :
    correctedPressure n Γ β 1 (shiftedMark (β^2/4) K D) - β^2/4 * ‖D‖^2 ≤
      physicalPressure n Γ β K := by
  let L := shiftedMark (β^2/4) K D
  unfold correctedPressure physicalPressure quenched
  have e : (∫ _ : Sample n, β^2/4 * ‖D‖^2 ∂disorder n) = β^2/4 * ‖D‖^2 := by simp
  rw [one_pow,one_mul,← e,← integral_sub (pressure_int hg hb ..) (integrable_const _)]
  apply integral_mono ((pressure_int hg hb ..).sub (integrable_const _)) (pressure_int hg hb ..)
  intro g
  have u := continuum_lower hg hb 1 0 (by positivity : 0 ≤ β^2/4) K D g
  rw [touched,zero_sub] at u
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) (volume_pos hg hb ..)) u
  rw [Real.log_mul (Real.exp_pos _).ne' (volume_pos hg hb ..).ne',Real.log_exp] at h
  change Real.log (volumeZ Γ β 1 (-(β^2/4)) L g)/n - _ ≤ Real.log (volumeZ Γ β 1 0 K g)/n
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : (0:ℝ) < n),add_mul,div_mul_cancel₀ _ (by positivity)]
  unfold L;linarith

-- REPORTS
end SK
end
end
#check SK.square_completion
#print axioms SK.square_completion
#check SK.continuum_lower
#print axioms SK.continuum_lower
#check SK.continuum_cover
#print axioms SK.continuum_cover
#check SK.physical_contact_lower
#print axioms SK.physical_contact_lower
