module
public import Atlas13
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix
namespace EAC.ResultI.Count.HP.Geo

def sample14 (d : ℕ) (i : Fin d) : ℝ := ((i.val : ℝ)+1) / ((d:ℝ)+1)

theorem sample14_mem {d : ℕ} (i : Fin d) : sample14 d i ∈ Ioo (0:ℝ) 1 := by
  have hd : (0:ℝ) < (d:ℝ)+1 := by positivity
  refine ⟨by unfold sample14; positivity,(div_lt_one hd).mpr ?_⟩
  have hi : (i:ℝ) < d := by exact_mod_cast i.isLt
  linarith

theorem sample14_inj (d : ℕ) : Function.Injective (sample14 d) := by
  intro i j h
  have hd : (d:ℝ)+1 ≠ 0 := by positivity
  have h' := (div_left_inj' hd).mp h
  apply Fin.ext
  exact_mod_cast (add_right_cancel h' : (i.val:ℝ) = j.val)

/-- Coefficient control from samples alone. The constant depends only on degree. -/
theorem coeff_sample14 (d : ℕ) :
    ∃ B : ℕ, ∀ (c : Fin d → ℝ) {A : ℝ}, 0 ≤ A →
      (∀ k, |∑ j, c j * sample14 d k ^ j.val| ≤ A) → ∀ i, |c i| ≤ B*A := by
  classical
  let M := Matrix.vandermonde (sample14 d)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (sample14_inj d))
  obtain ⟨T,hT⟩ := Finite.bddAbove_range (fun i : Fin d => ∑ j, |M⁻¹ i j|)
  obtain ⟨N,hN⟩ := exists_nat_ge T
  refine ⟨N,?_⟩
  intro c A hA hb i
  have hrestore : M⁻¹ *ᵥ (M *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  have hval (k : Fin d) : |(M *ᵥ c) k| ≤ A := by
    simpa [M,Matrix.mulVec,dotProduct,mul_comm] using hb k
  calc
    |c i| = |∑ k, M⁻¹ i k * (M *ᵥ c) k| := congrArg abs (congrFun hrestore.symm i)
    _ ≤ ∑ k, |M⁻¹ i k * (M *ᵥ c) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |M⁻¹ i k| * A := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hval k) (abs_nonneg _)
    _ = (∑ k, |M⁻¹ i k|)*A := (Finset.sum_mul ..).symm
    _ ≤ N*A := mul_le_mul_of_nonneg_right ((hT (mem_range_self i)).trans hN) hA

/-- No coefficient-size hypothesis: boundedness on the open unit square
controls *all* coefficients by one number for this bidegree. -/
theorem coeff_bound_on_unit_square (d : ℕ) :
    ∃ B : ℕ, ∀ c : Fin d → Fin d → ℝ,
      (∀ x y : ℝ, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
        |∑ i, ∑ j, c i j * x ^ i.val * y ^ j.val| ≤ 1) →
      ∀ i j, |c i j| ≤ B := by
  obtain ⟨N,hN⟩ := coeff_sample14 d
  refine ⟨N*N,?_⟩
  intro c h i j
  have col (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) (a : Fin d) :
      |∑ b, c a b * y^b.val| ≤ N := by
    have hx (k : Fin d) :
        |∑ l, (∑ b, c l b * y^b.val) * (sample14 d k)^l.val| ≤ 1 := by
      simpa only [Finset.sum_mul,mul_right_comm (c _ _) (y ^ _) (_ ^ _)]
        using h (sample14 d k) y (sample14_mem k) hy
    simpa using hN (fun l => ∑ b, c l b * y^b.val) zero_le_one hx a
  exact_mod_cast hN (c i) (Nat.cast_nonneg N) (fun k => col (sample14 d k) (sample14_mem k) i) j

end EAC.ResultI.Count.HP.Geo
end
