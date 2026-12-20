module
public import SKWordLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open Matrix
def gauge (v : Cube n) (h : ℝ) := D (fun x => Real.exp (h*fieldSum v x))

theorem gauge_join (v : Cube n) (h k : ℝ) : gauge v h * gauge v k = gauge v (h+k) := by
  simp only [gauge,D,diagonal_mul_diagonal,add_mul,Real.exp_add,Complex.ofReal_mul]

theorem gauge_zero (v : Cube n) : gauge v 0 = 1 := by
  simp [gauge,D]

theorem gauge_star (v : Cube n) (h : ℝ) : star (gauge v h) = gauge v h := by
  ext i j
  simp only [gauge,D,star_apply,diagonal_apply]
  split_ifs with e <;> simp_all [-Complex.ofReal_exp]

def twist (v : Cube n) (h : ℝ) (A : SpinMat n) := gauge v h * A * gauge v (-h)

theorem twist_star (v : Cube n) (h : ℝ) (A : SpinMat n) :
    star (twist v h A) = twist v (-h) (star A) := by
  simp [twist,gauge_star,mul_assoc]

theorem twist_exp (v : Cube n) (h u : ℝ) (A : SpinMat n) :
    NormedSpace.exp (u • twist v h A) = twist v h (NormedSpace.exp (u • A)) := by
  let U : (SpinMat n)ˣ :=
    ⟨gauge v h,gauge v (-h), by rw [gauge_join,add_neg_cancel,gauge_zero],
      by rw [gauge_join,neg_add_cancel,gauge_zero]⟩
  unfold twist
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  exact NormedSpace.exp_units_conj U (u • A)

theorem twist_entry (v : Cube n) (h : ℝ) (A : SpinMat n) (x y : Cube n) :
    twist v h A x y = (Real.exp (h*(fieldSum v x-fieldSum v y)) : ℂ) * A x y := by
  simp only [twist,gauge,D,mul_diagonal,diagonal_mul,show h*(fieldSum v x-fieldSum v y) =
    h*fieldSum v x + -h*fieldSum v y by ring,Real.exp_add,Complex.ofReal_mul]
  ring

theorem twist_symm (v : Cube n) (h : ℝ) (d : Cube n → ℝ) (Γ : ℝ) :
    twist v (-h) (ham d Γ) + twist v h (ham d Γ) =
      (2:ℝ) • ham d (Γ * Real.cosh (2*h)) := by
  ext x y
  rw [Matrix.add_apply,twist_entry,twist_entry,neg_mul,← add_mul,add_comm,
    ← Complex.ofReal_add,← show 2 * Real.cosh (h*(fieldSum v x-fieldSum v y)) =
      Real.exp (h*(fieldSum v x-fieldSum v y)) + Real.exp (-(h*(fieldSum v x-fieldSum v y)))
      by rw [Real.cosh_eq];ring]
  let c := Real.cosh (h*(fieldSum v x-fieldSum v y))
  have a : (c:ℂ) * D d x y = D d x y := by
    by_cases e : x = y <;> simp [D,e,c]
  have b : (c:ℂ) * K n x y = (Real.cosh (2*h):ℂ) * K n x y := by
    rw [K,Matrix.sum_apply,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [X,of_apply]
    split
    · next e =>
      unfold c
      rw [← e,signed_change]
      cases f : x i <;> cases g : v i <;>
        norm_num [s,f,g,mul_comm h,Real.cosh_neg]
    · ring
  simp only [ham,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold c at a b
  linear_combination 2*a - 2*(Γ:ℂ)*b

-- REPORTS
end SK
end
end
#check SK.gauge_join
#print axioms SK.gauge_join
#check SK.gauge_zero
#print axioms SK.gauge_zero
#check SK.gauge_star
#print axioms SK.gauge_star
#check SK.twist_star
#print axioms SK.twist_star
#check SK.twist_exp
#print axioms SK.twist_exp
#check SK.twist_entry
#print axioms SK.twist_entry
#check SK.twist_symm
#print axioms SK.twist_symm
