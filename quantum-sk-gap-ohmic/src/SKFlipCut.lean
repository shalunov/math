module
public import SKFlipFirst

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable (d : Cube n → ℝ) (Γ : ℝ) {β s t : ℝ} (x y : Cube n) {W : Window}

theorem count_layer_nil (β s : ℝ) (W : Window) :
    tiltedLayer d Γ β s x y W 0 =
      (stay d s β x : ℂ) * (if x = y then 1 else 0) := by
  have e : tiltedLayer d Γ β s x y W 0 = layer d Γ β s x y [] 0 := by
    simp [tiltedLayer,layer,tiltedRay,tiltK,flips]
  rw [e,layer_nil,observe]

theorem count_layer_cut (hs : 0 ≤ s) (st : s ≤ t) {g : ℝ} (tb : t ≤ β) (h : Flat Γ W s t g) (k : ℕ) :
    tiltedLayer d Γ β s x y W (k+1) =
    (stay d s t x : ℂ) * tiltedLayer d Γ β t x y W (k+1) +
      ∑ i, ∫ u in s..t, count_branch d Γ x y β s W g k i u := by
  
  have sb := st.trans tb
  rw [count_layer_split d Γ x y hs sb, count_layer_split d Γ x y (hs.trans st) tb,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have j := count_jump_int d Γ x y hs sb W k i
  have a := j.mono_set (c := s) (d := t) (by
    rw [uIcc_of_le st,uIcc_of_le sb];exact Icc_subset_Icc le_rfl tb)
  have b := j.mono_set (c := t) (d := β) (by
    rw [uIcc_of_le tb,uIcc_of_le sb];exact Icc_subset_Icc st le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals a b,add_comm,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [uIoc_of_le tb] at hu
    exact count_jump_later d Γ x y W k i st hu.1
  · rw [intervalIntegral.integral_of_le st,intervalIntegral.integral_of_le st,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hu => count_jump_early d Γ x y tb h k i hu)

theorem count_branch_int (hs : 0 ≤ s) (st : s ≤ t) {g : ℝ} (tb : t ≤ β) (h : Flat Γ W s t g) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (count_branch d Γ x y β s W g k i) volume s t := by
  have sb := st.trans (tb)
  have j := (count_jump_int d Γ x y hs sb W k i).mono_set (c := s) (d := t) (by
    rw [uIcc_of_le st,uIcc_of_le sb];exact Icc_subset_Icc le_rfl (tb))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le st, IntegrableOn,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at j ⊢
  exact j.congr (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hu => count_jump_early d Γ x y tb h k i hu))

theorem count_trunc_cut (hs : 0 ≤ s) (st : s ≤ t) {g : ℝ} (tb : t ≤ β) (h : Flat Γ W s t g) (k : ℕ) :
    tiltedSum d Γ β s x y W (k+1) =
    (stay d s t x : ℂ) * tiltedSum d Γ β t x y W (k+1) +
      ∑ i, ∫ u in s..t, (stay d s u x * g : ℝ) *
        tiltedSum d Γ β u (Micro.flip i x) y W k := by
  unfold tiltedSum
  rw [sum_range_succ',sum_range_succ' (fun b => tiltedLayer d Γ β t x y W b)]
  simp_rw [count_layer_cut d Γ x y hs st tb h]
  rw [sum_add_distrib,← mul_sum,sum_comm (s := range k) (t := univ),mul_add,
    count_layer_nil,count_layer_nil,← stay_mul d s t β x,Complex.ofReal_mul]
  have z (i : Fin n) := intervalIntegral.integral_finsetSum
    (s := range k) (fun b _ => count_branch_int d Γ x y hs st tb h b i)
  simp_rw [← z,count_branch,← mul_sum]
  ring

theorem count_trunc_bnd_int (hs : 0 ≤ s) (st : s ≤ t) {g : ℝ} (tb : t ≤ β) (h : Flat Γ W s t g) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (fun u => (stay d s u x * g : ℝ) *
      tiltedSum d Γ β u (Micro.flip i x) y W k) volume s t := by
  simp only [tiltedSum,mul_sum]
  convert IntervalIntegrable.sum (range k) (fun b _ => count_branch_int d Γ x y hs st tb h b i) using 1 <;> try rfl
  funext u
  rw [Finset.sum_apply]
  rfl

theorem count_terminal (β : ℝ) (W : Window) (k : ℕ) :
    tiltedSum d Γ β β x y W (k+1) = if x = y then 1 else 0 := by
  unfold tiltedSum
  rw [sum_range_succ',count_layer_nil]
  have e (b : ℕ) : tiltedLayer d Γ β β x y W (b+1) = 0 := by
    unfold tiltedLayer
    apply integral_eq_zero_of_ae
    filter_upwards with w
    have h : ¬valid β β (b+1) w := by
      change Fin n × ℝ × Tape n b at w
      simp only [valid]
      exact fun p => lt_asymm p.1 p.2.1
    simp [tiltedRay,ray,density_support x h]
  simp [e,stay]

-- REPORTS
end SK
end
end
#check SK.count_layer_nil
#print axioms SK.count_layer_nil
#check SK.count_layer_cut
#print axioms SK.count_layer_cut
#check SK.count_branch_int
#print axioms SK.count_branch_int
#check SK.count_trunc_cut
#print axioms SK.count_trunc_cut
#check SK.count_trunc_bnd_int
#print axioms SK.count_trunc_bnd_int
#check SK.count_terminal
#print axioms SK.count_terminal
