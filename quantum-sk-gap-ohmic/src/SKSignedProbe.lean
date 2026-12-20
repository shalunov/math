module
public import SKLagDeficit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open Matrix

def fieldSum (v x : Cube n) := ∑ i, s x i * s v i

theorem signed_change (i : Fin n) (v x : Cube n) :
    fieldSum v x - fieldSum v (flip i x) = 2 * (s x i * s v i) := by
  rw [fieldSum,fieldSum,← sum_sub_distrib,sum_eq_single i]
  · cases h : x i <;> cases j : v i <;> norm_num [s,Micro.flip,h,j]
  · intro j _ hj
    simp [s,Micro.flip,hj]
  · simp

theorem signed_jump (i : Fin n) (v x : Cube n) :
    ((fieldSum v x : ℂ) - fieldSum v (flip i x))^2 = 4 := by
  rw [← Complex.ofReal_sub,signed_change]
  cases h : x i <;> cases j : v i <;> norm_num [s,h,j]

theorem field_star (v : Cube n) : star (D (fieldSum v)) = D (fieldSum v) := by
  ext i j
  simp only [D,star_apply,diagonal_apply]
  split_ifs with e <;> simp_all

theorem field_comm (v : Cube n) (A : Mat (Cube n)) (x y : Cube n) :
    bracket (D (fieldSum v)) (bracket A (D (fieldSum v))) x y =
      -A x y * ((fieldSum v x : ℂ) - fieldSum v y)^2 := by
  simp only [bracket,Matrix.sub_apply,D,diagonal_mul,mul_diagonal]
  ring

theorem field_double (v : Cube n) (d : Cube n → ℝ) (Γ : ℝ) :
    bracket (D (fieldSum v)) (bracket (ham d Γ) (D (fieldSum v))) =
      (4 * (Γ:ℂ)) • K n := by
  ext x y
  rw [field_comm,ham,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  have a : D d x y * ((fieldSum v x : ℂ) - fieldSum v y)^2 = 0 := by
    by_cases e : x = y <;> simp [D,e]
  have b : K n x y * ((fieldSum v x : ℂ) - fieldSum v y)^2 = 4*K n x y := by
    rw [K,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [X,of_apply]
    split
    · next e => rw [← e,signed_jump];ring
    · ring
  linear_combination -a + (Γ:ℂ)*b

theorem diagonal_bracket_zero {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
    (F : Frame H) (p : ι → ℝ) (A : Mat ι) : expect F p (bracket H A) = 0 := by
  rw [expect_diag]
  simp [entry_bracket,gap]

theorem double_mean {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
    (F : Frame H) (p : ι → ℝ) (A : Mat ι) (ha : star A = A) :
    (2:ℂ) * (↑(∑ k, wt F p A k * gap F k) : ℂ) = expect F p (bracket A (bracket H A)) := by
  have e : bracket A (bracket H A) + bracket H (A*A) = A * bracket H A + A * bracket H A := by
    rw [bracket_prod,bracket]
    abel
  rw [signed_mean F p A ha,two_mul,← Micro.exp_add,← e,Micro.exp_add,diagonal_bracket_zero,add_zero]

theorem probe_first (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (β : ℝ) :
    let F := basis d Γ
    ∑ k, wt F (pop F β) (D (fieldSum v)) k * Micro.tilt β |gap F k| ≤ 2*Γ*n := by
  let F := basis d Γ
  have a := double_mean F (pop F β) _ (field_star v)
  rw [field_double,exp_scale,folded_first F β _ (field_star v)] at a
  have b : (expect F (pop F β) (K n)).re ≤ n := by
    rw [expect_diag,Complex.re_sum]
    calc
      _ ≤ ∑ i, pop F β i * n := sum_le_sum fun i _ => by
        simp only [Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (K_bound F i) (pop_nn F β i)
      _ = n := by rw [← Finset.sum_mul,pop_sum,one_mul]
  have c := congrArg Complex.re a
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,Complex.mul_im,mul_zero,add_zero] at c
  change ∑ k, wt F (pop F β) (D (fieldSum v)) k * Micro.tilt β |gap F k| ≤ _
  linarith only [c,mul_le_mul_of_nonneg_left b hg]

-- REPORTS
end SK
end
end
#check SK.signed_change
#print axioms SK.signed_change
#check SK.signed_jump
#print axioms SK.signed_jump
#check SK.field_star
#print axioms SK.field_star
#check SK.field_comm
#print axioms SK.field_comm
#check SK.field_double
#print axioms SK.field_double
#check SK.diagonal_bracket_zero
#print axioms SK.diagonal_bracket_zero
#check SK.double_mean
#print axioms SK.double_mean
#check SK.probe_first
#print axioms SK.probe_first
