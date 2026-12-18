module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.RealBasis
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {B C : Mat n} {D E : ℝ}
def part (A : Spin n → Prop) (v : Spin n → ℝ) (x : Spin n) := if A x then v x else 0
def low (A : Spin n → Prop) (v : Spin n → ℝ) (x : Spin n) := if A x then 0 else v x

theorem parts (A : Spin n → Prop) (v : Spin n → ℝ) :
    energy (part A v) + energy (low A v) = energy v := by
  unfold energy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold part low; split <;> ring

theorem low_dot (A : Spin n → Prop) (v w : Spin n → ℝ) :
    dot (low A v) w = dot (low A w) v := by
  exact sum_congr rfl fun x _ => by unfold low; split <;> ring

theorem low_total (A : Spin n → Prop) (h : B.IsHermitian) (v : Spin n → ℝ) :
    ∑ i, (dot (low A (col h i)) v)^2 ≤ energy v := by
  simp_rw [low_dot A _ v,parseval_sq]
  exact le_of_le_of_eq (le_add_of_nonneg_left (energy_nn _)) (parts A v)

theorem part_total (A : Spin n → Prop) (h : B.IsHermitian) (x : Spin n) :
    ∑ i, (part A (col h i) x)^2 ≤ 1 := by
  by_cases hx : A x
  · simp only [part,if_pos hx,row_unit,le_refl]
  simp [part,hx]

theorem tangent (b x : ℝ) : Real.exp b * (1-b+x) ≤ Real.exp x := by
  rw [← le_div_iff₀' (Real.exp_pos _),← Real.exp_sub]
  linarith [Real.add_one_le_exp (x-b)]

theorem weighted_tangent {ι : Type} [Fintype ι] (v f : ι → ℝ) (b : ℝ) :
    Real.exp b * ((1-b)*(∑ i, (v i)^2)+∑ i, (v i)^2*f i) ≤
      ∑ i, (v i)^2*Real.exp (f i) := by
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (tangent b (f i)) (sq_nonneg (v i)))

theorem perturb (h : B.IsHermitian) (hc : C.IsHermitian)
    (hf : ∀ v, form B v ≤ D*energy v + form C v) :
    trace (exp B) ≤ Real.exp D * trace (exp C) := by
  rw [trExp h,trExp hc]
  have h₁ (i) : Real.exp (h.eigenvalues i) ≤ Real.exp D *
      ∑ j, dot (col h i) (col hc j)^2 * Real.exp (hc.eigenvalues j) := by
    let b := h.eigenvalues i-D
    have hw := weighted_tangent (fun j => dot (col h i) (col hc j)) hc.eigenvalues b
    rw [parseval_sq,col_unit,expansion] at hw
    have hh := hf (col h i)
    rw [col_unit,eigen_form] at hh
    rw [show h.eigenvalues i = D+b by unfold b;ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact le_trans (le_mul_of_one_le_right (Real.exp_pos _).le (by unfold b; linarith)) hw
  refine (sum_le_sum (s:=univ) fun i _ => h₁ i).trans_eq ?_
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  have he (i) : dot (col h i) (col hc j) = dot (col hc j) (col h i) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he,← sum_mul,parseval_sq,col_unit,one_mul]

theorem two_parts (A : Spin n → Prop) (f : Spin n → ℝ) (h : B.IsHermitian) (hc : C.IsHermitian)
    (hf : ∀ v, form B v ≤ (∑ x, (part A v x)^2*f x) + (E*energy (low A v)+form C (low A v))) :
    trace (exp B) ≤ (∑ x, Real.exp (f x)) + Real.exp E * trace (exp C) := by
  rw [trExp h,trExp hc]
  have h₁ (i) : Real.exp (h.eigenvalues i) ≤
      (∑ x, (part A (col h i) x)^2*Real.exp (f x)) +
      ∑ j, (dot (low A (col h i)) (col hc j))^2*Real.exp (E+hc.eigenvalues j) := by
    let v := col h i
    let b := h.eigenvalues i
    have hu := weighted_tangent (part A v) f b
    have hv := weighted_tangent (fun j => dot (low A v) (col hc j)) (fun j => E+hc.eigenvalues j) b
    simp only [mul_add,sum_add_distrib,← sum_mul,parseval_sq,expansion] at hv
    refine le_trans ?_ (add_le_add hu hv)
    rw [← mul_add,← mul_add,← mul_add,← energy]
    have ht : form B v = b := eigen_form h i
    have he : energy (part A v)+energy (low A v)=1 := (parts A v).trans (col_unit h i)
    apply le_mul_of_one_le_right (Real.exp_pos _).le
    linarith [hf v,congrArg (fun x => b*x) he]
  refine (sum_le_sum (s:=univ) fun i _ => h₁ i).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [← sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (part_total A h x)
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul,← Real.exp_add]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (low_total A h _).trans_eq (col_unit hc j)
end Paper3.Cut
