module
public import SKBathLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem good_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) (hd : 0 < δ) :
    ∃ B : ∀ n, Set (Sample n), SmallEvent disorder B ∧
      ∀ᶠ n in atTop, ∀ g ∉ B n, Real.exp (-(n*δ)) ≤ bathRatio Γ β K D g := by
  let j : ℝ × Kern := (-(β^2/4),shiftedMark (β^2/4) K D)
  let s : Finset (ℝ × Kern) := {(0,K),j}
  have h := physicalF_exact hg hb
  refine ⟨_,small_menu s (exception_small hg hb (show 0 < δ/3 by positivity)),?_⟩
  change contactValue β (physicalF Γ β) K D = _ at d
  have t := ((marked_pressure_limit hg hb h K).sub (pass_contact h K D)).eventually
    (gt_mem_nhds (show envelope β (physicalF Γ β) K - contactValue β (physicalF Γ β) K D < δ/3
      by rw [d,sub_self];positivity))
  filter_upwards [eventually_gt_atTop 0,t] with n hn u g b
  have p (x) (hx : x ∈ s) : |centeredMark Γ β x.1 x.2 g| < δ/3 :=
    lt_of_not_ge fun l => b (Set.mem_iUnion₂.mpr ⟨x,hx,l⟩)
  have f := (abs_lt.mp (p (0,K) (by simp [s]))).2
  have v := (abs_lt.mp (p j (by simp [s]))).1
  have a : volumeZ Γ β 1 0 K g = Real.exp (n*samplePressure Γ β 1 0 g K) := by
    rw [samplePressure,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.exp_log (volume_pos hg hb ..)]
  rw [bathRatio,markedZ,le_div_iff₀ (volume_pos hg hb ..),a,touched_exp hg hb hn,
    ← Real.exp_add,Real.exp_le_exp,← mul_neg,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [j,centeredMark,physicalPressure,correctedPressure,contactValue,one_pow,one_mul] at f v u ⊢
  linarith

theorem bath_distance (n : ℕ) (β : ℝ) (D : Kern) :
    Measurable (fun p : History n => ‖D-Qblock β p‖^2) := by
  simp only [norm_sub_sq_real]
  exact (measurable_const.sub (measurable_const.mul (test_meas n β D))).add (quad_meas n β)

theorem penalty_unit (β : ℝ) (D : Kern) (p : History n) : bathPenalty β D p ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem penalty_tame (n : ℕ) (β : ℝ) (D : Kern) : Tame (bathPenalty β D (n:=n)) :=
  ⟨(measurable_const.mul (bath_distance n β D)).neg.exp,1,fun p =>
    (abs_of_pos (Real.exp_pos _)).trans_le (penalty_unit β D p)⟩

theorem bath_cut (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n)
    {A : Set (History n)} (ma : MeasurableSet A) {b : ℝ}
    (u : ∀ p ∈ A, bathPenalty β D p ≤ b)  :
    bathRatio Γ β K D g * (correctedLaw Γ β (shiftedMark (β^2/4) K D) g).real A ≤
      b * (tiltedPathLaw Γ β K g).real A := by
  have w := tilted_prob hg hb K g
  rw [← integral_indicator_one ma,← integral_indicator_one ma,ratio_law hg hb,
    ← integral_const_mul]
  have l : Integrable (fun p => b * A.indicator (1 : History n → ℝ) p)
      (tiltedPathLaw Γ β K g) := ((integrable_const _).indicator ma).const_mul b
  have k (p) : bathPenalty β D p * A.indicator (1 : History n → ℝ) p ≤
      b * A.indicator (1 : History n → ℝ) p := by
    by_cases e : p ∈ A
    · simpa [e] using u p e
    simp [e]
  have i : Tame (A.indicator (1 : History n → ℝ)) := by
    refine ⟨measurable_const.indicator ma,1,fun p => ?_⟩
    by_cases e : p ∈ A <;> simp [e]
  exact integral_mono (tame_int (tame_mul (penalty_tame n β D) i)) l k

-- REPORTS
end SK
end
end
#check SK.good_contact
#print axioms SK.good_contact
#check SK.bath_distance
#print axioms SK.bath_distance
#check SK.penalty_unit
#print axioms SK.penalty_unit
#check SK.penalty_tame
#print axioms SK.penalty_tame
#check SK.bath_cut
#print axioms SK.bath_cut
