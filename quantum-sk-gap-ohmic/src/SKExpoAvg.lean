module
public import SKWindow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}

def expoZ (μ : Measure P) (V : P → ℝ) := ∫ p, Real.exp (V p) ∂μ
def expoE (μ : Measure P) (V f : P → ℝ) :=
  (∫ p, Real.exp (V p) * f p ∂μ) / expoZ μ V

theorem expo_pos (h : Tame V) : 0 < expoZ μ V := by
  apply (integral_pos_iff_support_of_nonneg_ae _ (tame_int (tame_exp h))).mpr
  · rw [show Function.support (fun p => Real.exp (V p)) = Set.univ from
      Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne'),measure_univ]
    exact zero_lt_one
  exact Eventually.of_forall fun _ => (Real.exp_pos _).le

theorem expo_int (h : Tame V) (a : Tame f) :
    Integrable (fun p => Real.exp (V p) * f p) μ := tame_int (tame_mul (tame_exp h) a)

theorem expo_bound (h : Tame V) (a : Tame f) {C : ℝ} (r : ∀ p, |f p| ≤ C) :
    |expoE μ V f| ≤ C := by
  rw [expoE,abs_div,abs_of_pos (expo_pos h),(div_le_iff₀ (expo_pos h)),mul_comm C,expoZ,
    ← integral_mul_const]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have u := (tame_int (μ:=μ) (tame_exp h)).mul_const C
  apply integral_mono (expo_int h a).abs u
  intro p
  change |Real.exp (V p) * f p| ≤ Real.exp (V p) * C
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (r p) (Real.exp_pos _).le

theorem expo_plus (h : Tame V) (a : Tame f) (b : Tame g) :
    expoE μ V (fun p => f p + g p) = expoE μ V f + expoE μ V g := by
  simp only [expoE,mul_add,integral_add (expo_int h a) (expo_int h b),add_div]

theorem expo_cmul (μ : Measure P) (V f : P → ℝ) (c : ℝ) :
    expoE μ V (fun p => c * f p) = c * expoE μ V f := by
  simp only [expoE,mul_left_comm _ c,integral_const_mul,mul_div_assoc]

theorem expo_sum {F : ι → P → ℝ} (h : Tame V) (a : ∀ i, Tame (F i)) :
    expoE μ V (fun p => ∑ i, F i p) = ∑ i, expoE μ V (F i) := by
  simp only [expoE,Finset.mul_sum,integral_finsetSum _ (fun i _ => expo_int h (a i)),Finset.sum_div]

theorem expo_nonneg (h : Tame V) (a : ∀ p, 0 ≤ f p) : 0 ≤ expoE μ V f :=
  div_nonneg (integral_nonneg (fun p => mul_nonneg (Real.exp_pos _).le (a p))) (expo_pos h).le

theorem log_expo_bound (h : Tame V) {C : ℝ} (r : ∀ p, |V p| ≤ C) :
    |Real.log (expoZ μ V)| ≤ C := by
  have e : Real.exp (-C) ≤ expoZ μ V := by
    simpa [expoZ] using integral_mono (μ:=μ) (integrable_const (Real.exp (-C))) (tame_int (tame_exp h))
      (fun p => Real.exp_le_exp.mpr (abs_le.mp (r p)).1)
  have d : expoZ μ V ≤ Real.exp C := by
    simpa [expoZ] using integral_mono (μ:=μ) (tame_int (tame_exp h)) (integrable_const (Real.exp C))
      (fun p => Real.exp_le_exp.mpr (abs_le.mp (r p)).2)
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (expo_pos h)).mpr e,
    (Real.log_le_iff_le_exp (expo_pos h)).mpr d⟩

variable {A B : ℝ → P → ℝ}
theorem expo_diff (a : LocalCap A) (b : LocalCap B)
    (d : ∀ t p, HasDerivAt (fun u => A u p) (B t p) t) (t : ℝ) :
    HasDerivAt (fun u => expoZ μ (A u)) (∫ p, Real.exp (A t p) * B t p ∂μ) t :=
  window_diff (window_exp a) (window_mul (window_exp a) b) (fun u p => (d u p).exp) t

theorem log_expo_diff (a : LocalCap A) (b : LocalCap B)
    (d : ∀ t p, HasDerivAt (fun u => A u p) (B t p) t) (t : ℝ) :
    HasDerivAt (fun u => Real.log (expoZ μ (A u))) (expoE μ (A t) (B t)) t :=
  (expo_diff a b d t).log (expo_pos (local_tame a t)).ne'

theorem avg_diff (a : LocalCap A) (b : LocalCap B)
    (d : ∀ t p, HasDerivAt (fun u => A u p) (B t p) t) (t : ℝ) (hf : Tame f) :
    HasDerivAt (fun u => expoE μ (A u) f)
      (expoE μ (A t) (fun p => B t p * f p) - expoE μ (A t) f * expoE μ (A t) (B t)) t := by
  have n := window_diff (μ:=μ) (window_mul (window_exp a) (fixed_window hf))
    (window_mul (window_mul (window_exp a) b) (fixed_window hf))
    (fun u p => ((d u p).exp.mul_const (f p))) t
  have z := (expo_pos (μ:=μ) (local_tame a t)).ne'
  have e := n.div (expo_diff a b d t) z
  unfold expoE
  convert e using 1
  all_goals try rfl
  all_goals simp only [mul_assoc]
  all_goals field_simp

-- REPORTS
end SK
end
end
#check SK.expo_pos
#print axioms SK.expo_pos
#check SK.expo_int
#print axioms SK.expo_int
#check SK.expo_bound
#print axioms SK.expo_bound
#check SK.expo_plus
#print axioms SK.expo_plus
#check SK.expo_cmul
#print axioms SK.expo_cmul
#check SK.expo_sum
#print axioms SK.expo_sum
#check SK.expo_nonneg
#print axioms SK.expo_nonneg
#check SK.log_expo_bound
#print axioms SK.log_expo_bound
#check SK.expo_diff
#print axioms SK.expo_diff
#check SK.log_expo_diff
#print axioms SK.log_expo_diff
#check SK.avg_diff
#print axioms SK.avg_diff
