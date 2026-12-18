module

public import Paper3.Model
@[expose] public section

noncomputable section
open Matrix Finset
namespace Paper3

/-- Signed eigenvalues. In particular m may be odd. -/
theorem power_sum {ι : Type} [Fintype ι] (v : ι → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ i, v i ^ m ≤ (∑ i, v i ^ 2) ^ ((m:ℝ)/2) := by
  let S := ∑ i, v i ^ 2
  have hs : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  rw [Real.rpow_div_two_eq_sqrt _ hs,Real.rpow_natCast]
  have he : ∀ i, |v i| ≤ Real.sqrt S := by
    intro i
    rw [← Real.sqrt_sq_eq_abs (v i)]
    exact Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  calc
    _ ≤ ∑ i, v i ^ 2 * Real.sqrt S ^ k := by
      apply sum_le_sum
      intro i _
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (he i) k)) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,pow_add,Real.sq_sqrt hs]

theorem signed_trace {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (h : K.IsHermitian) {m : ℕ} (hm : 2 ≤ m) :
    trace (K^m) ≤ trace (K^2) ^ ((m:ℝ)/2) := by
  rw [trPow h,trPow h]
  exact power_sum _ hm

theorem raw_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (h : ∀ i j, 0 ≤ K i j) (m : ℕ) : 0 ≤ trace (K^m) := by
  have aux (k : ℕ) : ∀ i j, 0 ≤ (K^k) i j := by
    induction k with
    | zero => intro i j; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih i l) (h l j)
  exact sum_nonneg fun i _ => aux m i i

/-- The exact finite normalization, for the average of a raw trace over initial signs. -/
theorem block_entropy {n m : ℕ} {K : Matrix (Spin n) (Spin n) ℝ}
    (h : K.IsHermitian) (hm : 2 ≤ m) :
    2 * trace (K^m) / (2:ℝ)^n ≤
    2 * (2:ℝ) ^ ((n:ℝ) * ((m:ℝ)/2 - 1)) *
      (trace (K^2) / (2:ℝ)^n) ^ ((m:ℝ)/2) := by
  have ht : 0 ≤ trace (K^2) := by rw [trPow h]; exact sum_nonneg fun i _ => sq_nonneg _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (signed_trace h hm)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
  rw [Real.div_rpow ht (by positivity), Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_sub (by positivity),Real.rpow_one]
  field_simp

theorem join_defect {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : E} {η : ℝ} (hv : ‖v‖ = 1) (hx : ‖x-v‖ ≤ η) (hy : ‖y-v‖ ≤ η)
    (hη : η ≤ 1) :
    1 - ‖(2:ℝ)⁻¹ • (x+y)‖ ^ 2 ≤ 2*η-η^2 := by
  have hu : ‖(2:ℝ)⁻¹ • (x+y) - v‖ ≤ η := by
    rw [show (2:ℝ)⁻¹ • (x+y) - v = (2:ℝ)⁻¹ • ((x-v)+(y-v)) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [norm_add_le (x-v) (y-v)]
  have h := norm_sub_norm_le v ((2:ℝ)⁻¹ • (x+y))
  rw [norm_sub_rev,hv] at h
  nlinarith [sq_le_sq' (by linarith [norm_nonneg ((2:ℝ)⁻¹ • (x+y))] :
    -(‖(2:ℝ)⁻¹ • (x+y)‖) ≤ 1-η) (by linarith : 1-η ≤ ‖(2:ℝ)⁻¹ • (x+y)‖)]

theorem cold_scaling (a β L Γ p M : ℝ) (h : M*L=2*β) :
    (M/2-1)*Real.log 2 + M/2*(L*a-Real.log 2+L*Γ^2/(2*a*p)) =
      β*a-Real.log 2+β*Γ^2/(2*a*p) := by
  have hβ : β = M*L/2 := by linarith
  rw [hβ]; ring
end Paper3
