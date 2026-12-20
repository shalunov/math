module
public import SKFirstFlip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable (d : Cube n → ℝ) (Γ : ℝ) {β s t : ℝ} (x y : Cube n) {m : Plan n}

theorem layer_nil (β s : ℝ) (m : Plan n) :
    layer d Γ β s x y m 0 =
      (stay d s β x : ℂ) * (if x = y then observe (fun _ => x) m else 0) := by
  rw [layer,baseTape,integral_dirac' _ _ (ray_meas d Γ β s x y m 0).stronglyMeasurable]
  rfl

theorem layer_cut (hs : 0 ≤ s) (st : s ≤ t) (h : ordered β t m) (k : ℕ) :
    layer d Γ β s x y m (k+1) =
    (stay d s t x : ℂ) * layer d Γ β t x y m (k+1) +
      ∑ i, ∫ u in s..t, branch d Γ x y β s m k i u := by
  have tb := ordered_end h
  have sb := st.trans tb
  rw [layer_split d Γ x y hs sb, layer_split d Γ x y (hs.trans st) tb,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have j := jump_int d Γ x y hs sb m k i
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
    exact jump_later d Γ x y m k i st hu.1
  · rw [intervalIntegral.integral_of_le st,intervalIntegral.integral_of_le st,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hu => jump_early d Γ x y h k i hu)

theorem branch_int (hs : 0 ≤ s) (st : s ≤ t) (h : ordered β t m) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (branch d Γ x y β s m k i) volume s t := by
  have sb := st.trans (ordered_end h)
  have j := (jump_int d Γ x y hs sb m k i).mono_set (c := s) (d := t) (by
    rw [uIcc_of_le st,uIcc_of_le sb];exact Icc_subset_Icc le_rfl (ordered_end h))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le st, IntegrableOn,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at j ⊢
  exact j.congr (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hu => jump_early d Γ x y h k i hu))

theorem trunc_cut (hs : 0 ≤ s) (st : s ≤ t) (h : ordered β t m) (k : ℕ) :
    truncDy d Γ β s x y m (k+1) =
    (stay d s t x : ℂ) * truncDy d Γ β t x y m (k+1) +
      ∑ i, ∫ u in s..t, (stay d s u x * Γ : ℝ) *
        truncDy d Γ β u (Micro.flip i x) y m k := by
  unfold truncDy
  rw [sum_range_succ',sum_range_succ' (fun b => layer d Γ β t x y m b)]
  simp_rw [layer_cut d Γ x y hs st h]
  rw [sum_add_distrib,← mul_sum,sum_comm (s := range k) (t := univ),mul_add,
    layer_nil,layer_nil,← stay_mul d s t β x,Complex.ofReal_mul]
  have z (i : Fin n) := intervalIntegral.integral_finsetSum
    (s := range k) (fun b _ => branch_int d Γ x y hs st h b i)
  simp_rw [← z,branch,← mul_sum]
  ring

theorem trunc_bnd_int (hs : 0 ≤ s) (st : s ≤ t) (h : ordered β t m) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (fun u => (stay d s u x * Γ : ℝ) *
      truncDy d Γ β u (Micro.flip i x) y m k) volume s t := by
  simp only [truncDy,mul_sum]
  convert IntervalIntegrable.sum (range k) (fun b _ => branch_int d Γ x y hs st h b i) using 1 <;> try rfl
  funext u
  rw [Finset.sum_apply]
  rfl

theorem mark_here (β s : ℝ) (a : Cube n → ℂ) (m : Plan n) (k : ℕ) :
    truncDy d Γ β s x y ((s,a)::m) k = a x * truncDy d Γ β s x y m k := by
  unfold truncDy layer
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : valid β s b w
  · simp only [ray,observe,trajectory,path_initial hw le_rfl x]
    split <;> ring
  · simp [ray,density_support x hw]

theorem terminal (β : ℝ) (k : ℕ) :
    truncDy d Γ β β x y [] (k+1) = if x = y then 1 else 0 := by
  unfold truncDy
  rw [sum_range_succ',layer_nil]
  have e (b : ℕ) : layer d Γ β β x y [] (b+1) = 0 := by
    unfold layer
    apply integral_eq_zero_of_ae
    filter_upwards with w
    have h : ¬valid β β (b+1) w := by
      change Fin n × ℝ × Tape n b at w
      simp only [valid]
      exact fun p => lt_asymm p.1 p.2.1
    simp [ray,density_support x h]
  simp [e,stay,observe]

-- REPORTS
end SK
end
end
#check SK.layer_nil
#print axioms SK.layer_nil
#check SK.layer_cut
#print axioms SK.layer_cut
#check SK.branch_int
#print axioms SK.branch_int
#check SK.trunc_cut
#print axioms SK.trunc_cut
#check SK.trunc_bnd_int
#print axioms SK.trunc_bnd_int
#check SK.mark_here
#print axioms SK.mark_here
#check SK.terminal
#print axioms SK.terminal
