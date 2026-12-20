module
public import SKColdCurrentCyclicMesh
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace SKCold.Current

/-- Exact gap between the full physical rectangular quadrature including both
endpoints and the genuine cyclic r-site action excluding the duplicate last
endpoint. There are 2r+1, not r², extra terms even when the kernel is not
pointwise symmetric. -/
theorem duplicatedTerminalAction_bound {r : ℕ} (h B : ℝ)
    (A : Fin (r+1) → Fin (r+1) → ℝ) (hn : ∀ i j, |A i j|≤B) :
    |(h^2/2)*(∑ i : Fin (r+1),∑ j : Fin (r+1), A i j) -
      (h^2/2)*(∑ i : Fin r,∑ j : Fin r, A i.castSucc j.castSucc)| ≤
      (h^2/2)*((2:ℝ)*r+1)*B := by
  let m := Fin.last r
  let X := ∑ i : Fin r,∑ j : Fin r, A i.castSucc j.castSucc
  let C := ∑ i : Fin r, A i.castSucc m
  let D := ∑ j : Fin r, A m j.castSucc
  have he : (∑ i : Fin (r+1),∑ j : Fin (r+1), A i j)=X+C+D+A m m := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc,m,X,C,D,Finset.sum_add_distrib]
    ring
  have hc : |C|≤(r:ℝ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin r, B := Finset.sum_le_sum fun i _ => hn i.castSucc m
      _ = _ := by simp [nsmul_eq_mul]
  have hd : |D|≤(r:ℝ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin r, B := Finset.sum_le_sum fun j _ => hn m j.castSucc
      _ = _ := by simp [nsmul_eq_mul]
  have hs : |C+D+A m m|≤((2:ℝ)*r+1)*B := by
    calc
      _ ≤ |C+D|+|A m m| := abs_add_le _ _
      _ ≤ (|C|+|D|)+|A m m| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((r:ℝ)*B+(r:ℝ)*B)+B := add_le_add (add_le_add hc hd) (hn m m)
      _ = _ := by ring
  rw [he]
  change |(h^2/2)*(X+C+D+A m m)-(h^2/2)*X|≤_
  rw [show (h^2/2)*(X+C+D+A m m)-(h^2/2)*X = (h^2/2)*(C+D+A m m) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0≤h^2/2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end SKCold.Current
end
#print axioms SKCold.Current.duplicatedTerminalAction_bound
