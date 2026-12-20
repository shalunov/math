module
public import SKFDirac

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem single_mark_le (β : ℝ) (X : Kern) (p : History 1) : |localMark β X p| ≤ ‖X‖ := by
  rw [localMark,Nat.cast_one,one_mul]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))

theorem fixed_norm_le (hg : 0 ≤ Γ) (hb : 0 < β) (q : ringFixed Γ β X D) :
    ‖D‖ ≤ 1 := by
  have := free_prob hg hb 1
  have v := (expo_bound (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
    (local_tilt_tame β D 1) (single_mark_le β D))
  rw [q,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at v
  nlinarith

theorem one_loop_variance (hg : 0 ≤ Γ) (hb : 0 < β) :
    (∫ p, 1 - timeMean β 0 p ^ 2 ∂freeLoops 1 Γ β) ≤ Γ*β/3 := by
  let v : Cube 1 := fun _ => false
  have e (p : History 1) (t : ℝ) : film v p (β*t) = spin p 0 (β*t) := by
    simp [film,fieldSum,v,spin,SK.s]
  have r (p : History 1) :
      clockVar clock (fun t => film v p (β*t)) = 1 - timeMean β 0 p ^ 2 := by
    rw [var_expand clock (f:=fun t => film v p (β*t)) (tame_row (film_tame v β) p)]
    have i (t : ℝ) : spin p 0 (β*t) ^ 2 = 1 := by rw [← sq_abs,abs_spin,one_pow]
    simp_rw [e,i]
    simp [timeMean]
  have h := signed_clock_variance (0 : Cube 1 → ℝ) v hg hb
  simpa only [r,Nat.cast_one,mul_one,freeLoops] using h

theorem expo_loss (w : Tame f) (v : Tame g) (k : ∀ x, g x ≤ 1)
    (b : ∀ x, |f x| ≤ B) :
    1 - expoE μ f g ≤ Real.exp (2*B) * (∫ x, 1 - g x ∂μ) := by
  have i := tame_int (μ:=μ) (tame_exp w)
  have p := expo_pos (μ:=μ) w
  have j := tame_sub (tame_const 1) v
  have n : 0 ≤ ∫ x, 1 - g x ∂μ := integral_nonneg fun x => sub_nonneg.mpr (k x)
  have l : Real.exp (-B) ≤ expoZ μ f := by
    simpa only [integral_const,probReal_univ,one_smul,expoZ] using
      integral_mono (integrable_const (Real.exp (-B))) i
        (fun x => Real.exp_le_exp.mpr (abs_le.mp (b x)).1)
  rw [expoE]
  conv_lhs => lhs; rw [← div_self p.ne']
  rw [← sub_div,div_le_iff₀ p]
  have e : (∫ x, Real.exp (f x)*(1-g x) ∂μ) ≤ Real.exp B * ∫ x, 1-g x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (expo_int w j) ((tame_int j).const_mul _) fun x =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (b x)).2) (sub_nonneg.mpr (k x))
  rw [show (fun x => Real.exp (f x)*(1-g x)) = fun x =>
    Real.exp (f x)-Real.exp (f x)*g x by ext;ring,integral_sub i (expo_int w v)] at e
  exact e.trans (by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (mul_nonneg (Real.exp_pos _).le n))
    rw [mul_right_comm,← Real.exp_add,show 2*B + -B = B by ring])
-- REPORTS
end SK
end
end
#check SK.single_mark_le
#print axioms SK.single_mark_le
#check SK.fixed_norm_le
#print axioms SK.fixed_norm_le
#check SK.one_loop_variance
#print axioms SK.one_loop_variance
#check SK.expo_loss
#print axioms SK.expo_loss
