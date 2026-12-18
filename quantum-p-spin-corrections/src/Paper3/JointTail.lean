module

public import Paper3.TiltTail
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem one_upper (hn : 0 < n) (p : ℕ) (ht : 0 ≤ t) (x : Spin n) :
    (∫ g, hit t x g ∂disorder n p) ≤ Real.exp (-(n*t^2)) := by
  have hv : hit (p:=p) t x ≤ fun g => Real.exp (-(n*t^2))*density t x g := by
    intro g
    dsimp only
    unfold hit density
    split
    next h =>
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left h ht]
    positivity
  have hh := integral_mono ((hit_B p x t).int (disorder n p))
    ((density_int hn p x t).const_mul _) hv
  rwa [integral_const_mul,density_mean hn,mul_one] at hh

theorem symm (x y : Spin n) : overlap y x = overlap x y := by
  simp only [overlap,mul_comm (spin y _)]

theorem joint_exp (hn : 0 < n) (p : ℕ) (x y : Spin n) (s : ℝ) :
    (∫ g, Real.exp (s*U g x+s*U g y) ∂disorder n p) =
    Real.exp (n*s^2/2*(1+overlap x y ^ p)) := by
  have h := visitsLaplace (fun b : Bool => if b then x else y) (fun _ => s) p
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,overlap_self hn,
    symm x y,one_pow] at h
  rw [h]
  congr 1
  ring

theorem joint_chernoff (hn : 0 < n) (p : ℕ) (x y : Spin n) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ g, hit t x g * hit t y g ∂disorder n p) ≤
    Real.exp (-(2*s*(n*t))+n*s^2/2*(1+|overlap x y|^p)) := by
  have hi := Integrable.of_integral_ne_zero ((joint_exp hn p x y s).trans_ne (Real.exp_pos _).ne')
  have hh := integral_mono (((hit_B p x t).mul (hit_B p y t)).int (disorder n p))
    (hi.const_mul (Real.exp (-(2*s*(n*t))))) (by
      intro g
      dsimp only
      unfold hit
      split
      next hx =>
        split
        next hy =>
          rw [one_mul,← Real.exp_add,Real.one_le_exp_iff]
          linarith [mul_le_mul_of_nonneg_left hx hs,mul_le_mul_of_nonneg_left hy hs]
        rw [mul_zero]; positivity
      rw [zero_mul]; positivity)
  rw [integral_const_mul,joint_exp hn,← Real.exp_add] at hh
  refine hh.trans (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)) _))
  rw [← abs_pow]; exact le_abs_self _

theorem joint (hn : 0 < n) (p : ℕ) (x y : Spin n) (ht : 0 ≤ t) :
    (∫ g, hit t x g * hit t y g ∂disorder n p) ≤
    Real.exp (-(2*n*t^2)/(1+|overlap x y|^p)) := by
  refine (joint_chernoff hn p x y t (s:=2*t/(1+|overlap x y|^p)) (by positivity)).trans_eq ?_
  congr 1
  field_simp
  ring
end Paper3.High
