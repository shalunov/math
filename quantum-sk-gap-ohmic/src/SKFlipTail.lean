module
public import SKFlipCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
variable {d : Cube n → ℝ} {Γ β C s t : ℝ} {k : ℕ}

theorem count_advance {W : Window} {g L : ℝ} (gl : |g| ≤ |L|) (x y : Cube n) (A : Mat (Cube n)) 
    (hs : 0 ≤ s) (st : s ≤ t) (tb : t ≤ β) (h : Flat Γ W s t g) (hc : 0 ≤ C)
    (endE : ‖tiltedSum d Γ β t x y W (k+1) - A x y‖ ≤ tailD d L β C t (k+1))
    (inner : ∀ u ∈ Ioc s t, ∀ z, ‖tiltedSum d Γ β u z y W k -
      (propM d g u t * A) z y‖ ≤ tailD d L β C u k) :
    ‖tiltedSum d Γ β s x y W (k+1) - (propM d g s t * A) x y‖ ≤ tailD d L β C s (k+1) := by
  rw [count_trunc_cut d Γ x y hs st tb h,dyson_arc,add_sub_add_comm,← mul_sub,← sum_sub_distrib,
    ← tail_integral d L β C s t k]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ stay d s t x from (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left endE (Real.exp_pos _).le).trans
      (tail_arc x hc st (tb) _)
  · refine (norm_sum_le _ _).trans ?_
    rw [show (n : ℝ) = ((univ : Finset (Fin n)).card : ℝ) by simp,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    rw [← intervalIntegral.integral_sub (count_trunc_bnd_int d Γ x y hs st tb h k i)
      (flow_int d g s t x y A i)]
    refine intervalIntegral.norm_integral_le_of_norm_le st
      (Eventually.of_forall fun u hu => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (show 0 < stay d s u x from Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (inner u hu _) (mul_nonneg
      (Real.exp_pos _).le (abs_nonneg _))).trans
    rw [mul_right_comm]
    refine (mul_le_mul (tail_arc x hc hu.1.le (hu.2.trans tb) k) gl
      (abs_nonneg _) (by have := sub_nonneg.mpr tb;have := sub_nonneg.mpr (hu.2.trans tb);positivity)).trans_eq ?_
    unfold major
    ring


variable (d : Cube n → ℝ) (Γ β : ℝ)
theorem count_propagate (W : Window) {r g L : ℝ} (gl : |g| ≤ |L|) (y : Cube n) (A : Mat (Cube n))  {t B : ℝ}
    (tb : t ≤ β) (h : Flat Γ W r t g) (hb : 0 ≤ B)
    (endE : ∀ x k, ‖tiltedSum d Γ β t x y W (k+1) - A x y‖ ≤ tailD d L β B t (k+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → r ≤ s → s ≤ t → ∀ x k,
       ‖tiltedSum d Γ β s x y W k - (propM d g s t * A) x y‖ ≤ tailD d L β C s k := by
  have hh (x : Cube n) : ∃ c : ℝ, ∀ s ∈ Icc 0 t, ‖(propM d g s t * A) x y‖ ≤ c :=
    isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s => (propM d g s t * A) x y)
      (fun s _ => (propM_deriv d g t x y A s).continuousAt.continuousWithinAt)
  choose c hc using hh
  let C := B + ∑ x, |c x|
  have bc : B ≤ C := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have pos := hb.trans bc
  refine ⟨C,pos,fun s hs rs st x k => ?_⟩
  induction k generalizing s x with
  | zero =>
    simp only [tiltedSum,range_zero,sum_empty,zero_sub,norm_neg,tailD,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    apply (hc x s ⟨hs,st⟩).trans
    have h1 : c x ≤ C := (le_abs_self _).trans
      ((single_le_sum (f := fun z => |c z|) (fun _ _ => abs_nonneg _) (mem_univ x)).trans
        (le_add_of_nonneg_left hb))
    have h2 : 0 ≤ sizeD d := sum_nonneg fun _ _ => abs_nonneg _
    exact h1.trans (le_mul_of_one_le_left pos (Real.one_le_exp
      (mul_nonneg h2 (sub_nonneg.mpr (st.trans (tb))))))
  | succ k ih =>
    apply count_advance gl x y A hs st tb (fun v hv => h v ⟨rs.trans_lt hv.1,hv.2⟩) pos
    · refine (endE x k).trans ?_
      have he := sub_nonneg.mpr (tb)
      unfold tailD
      gcongr
    · exact fun u hu z => ih u (hs.trans hu.1.le) (rs.trans hu.1.le) hu.2 z

-- REPORTS
end SK
end
end
#check SK.count_advance
#print axioms SK.count_advance
#check SK.count_propagate
#print axioms SK.count_propagate
