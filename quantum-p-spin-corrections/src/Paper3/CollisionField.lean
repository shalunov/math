module

public import Paper3.StaticEnvelopes
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
open scoped Classical
def keep (g : Couplings n p) : Couplings n p := fun w => if Function.Injective w then g w else 0
def bad (x : Spin n) (w : Word n p) := if Function.Injective w then 0 else coeff x w
def W (g : Couplings n p) (x : Spin n) := ∑ w, bad x w * g w
def noise (g : Couplings n p) := univ.sup' univ_nonempty (fun x => |W g x|)
def errorCap (n p : ℕ) := Real.sqrt ((p.choose 2:ℝ)*(n+1)*Real.log 2)

theorem decomposition (g : Couplings n p) (x : Spin n) :
    U g x = U (keep g) x + W g x := by
  unfold U W
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  unfold bad keep
  split <;> ring

theorem variance_bound (hn : 0 < n) (p : ℕ) (x : Spin n) :
    (∑ w : Word n p, bad x w ^ 2) ≤ (p.choose 2:ℝ)/2 := by
  have h (w : Word n p) : bad x w ^ 2 = if Function.Injective w then 0 else (radial n p)^2 := by
    unfold bad
    split
    · norm_num
    rw [← coeff_abs x w,sq_abs]
  simp_rw [h]
  rw [sum_ite,sum_const_zero,zero_add,sum_const,← Fintype.card_subtype,
    Distinct.bad_card,nsmul_eq_mul,radial,Real.sq_sqrt (by positivity),
    Nat.cast_sub (Nat.descFactorial_le_pow n p),Nat.cast_pow,Nat.cast_choose_two]
  field_simp
  linarith [Distinct.birthday n p]

theorem noise_point (g : Couplings n p) : ∃ x, noise g = |W g x| := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun x => |W g x|)
  exact ⟨x,h⟩

theorem noise_nn (g : Couplings n p) : 0 ≤ noise g := by
  obtain ⟨x,hx⟩ := noise_point g
  rw [hx]; exact abs_nonneg _

theorem noise_bound (g : Couplings n p) (x : Spin n) : |W g x| ≤ noise g :=
  le_sup' (fun x => |W g x|) (mem_univ x)

theorem noise_int (n p : ℕ) : Integrable noise (disorder n p) := by
  have hw (x : Spin n) : Integrable (fun g => W g x) (disorder n p) := by
    unfold W
    apply integrable_finsetSum
    intro w _
    apply Integrable.const_mul
    have hi : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    exact (measurePreserving_eval (fun _ : Word n p => gaussianReal 0 1) w).integrable_comp
      hi.aestronglyMeasurable |>.mpr hi
  have hm : Continuous (noise (n:=n) (p:=p)) := by
    apply Continuous.finset_sup'_apply (f:=fun x g => |W g x|)
    intro x _
    unfold W; fun_prop
  apply (integrable_finsetSum univ (fun x _ => (hw x).abs)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro g
  obtain ⟨x,hx⟩ := noise_point g
  rw [Real.norm_eq_abs,abs_of_nonneg (noise_nn g),hx]
  exact single_le_sum (fun y _ => abs_nonneg (W g y)) (mem_univ _)

theorem W_exp (x : Spin n) (p : ℕ) (s : ℝ) :
    (∫ g, Real.exp (s*W g x) ∂disorder n p) =
    Real.exp (s^2*(∑ w : Word n p, bad x w ^ 2)/2) := by
  have hh := gaussianLaplace (fun w : Word n p => s*bad x w)
  simp only [mul_assoc,mul_pow,← mul_sum] at hh
  exact hh

theorem W_exp_bound (hn : 0 < n) (x : Spin n) (p : ℕ) (s : ℝ) :
    (∫ g, Real.exp (s*W g x) ∂disorder n p) ≤ Real.exp (s^2*(p.choose 2:ℝ)/4) := by
  rw [W_exp,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (variance_bound hn p x) (sq_nonneg s)]

theorem W_exp_int (x : Spin n) (p : ℕ) (s : ℝ) :
    Integrable (fun g => Real.exp (s*W g x)) (disorder n p) :=
  Integrable.of_integral_ne_zero ((W_exp x p s).trans_ne (Real.exp_pos _).ne')
end Paper3.High
