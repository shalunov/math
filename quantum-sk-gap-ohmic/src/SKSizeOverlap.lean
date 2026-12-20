module
public import SKSizeStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def retainedCoord (β : ℝ) (z : Replicas (n+1)) :=
  (∑ i : Fin n, timeMean β (Fin.castAdd 1 i) z.1 * timeMean β (Fin.castAdd 1 i) z.2) / n

theorem retained_abs (β : ℝ) (z : Replicas (n+1)) :
    |retainedCoord β z| ≤ 1 := by
  rw [retainedCoord,abs_div,Nat.abs_cast]
  by_cases e : n=0
  · simp [e]
  rw [div_le_iff₀ (by positivity),one_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mean_abs ..)).trans (mean_abs ..)

theorem enlarged_overlap (hn : 0 < n) (β : ℝ) (z : Replicas (n+1)) :
    staticCoord β z = cavityAmp n^2*retainedCoord β z +
      timeMean β (Fin.last n) z.1 * timeMean β (Fin.last n) z.2 / (n+1) := by
  rw [static_formula,Fin.sum_univ_castSucc,retainedCoord,cavity_amp_sq,Nat.cast_add,Nat.cast_one]
  simp only [show ∀ i : Fin n, Fin.castAdd 1 i = Fin.castSucc i from fun _ => rfl]
  field_simp


theorem coordinate_step (hn : 0 < n) (β : ℝ) (z : Replicas (n+1)) :
    |staticCoord β z - retainedCoord β z| ≤ 2/(n+1) := by
  let x := timeMean β (Fin.last n) z.1 * timeMean β (Fin.last n) z.2
  have r : |x| ≤ 1 := by
    unfold x
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mean_abs ..)).trans (mean_abs ..)
  rw [enlarged_overlap hn,cavity_amp_sq,show (n:ℝ)/(n+1)*retainedCoord β z + x/(n+1) -
    retainedCoord β z = (x-retainedCoord β z)/(n+1) by field_simp;ring,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<n+1)]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (by linarith [retained_abs β z])) (by positivity)

theorem coordinate_power (hn : 0 < n) (β : ℝ) (z : Replicas (n+1)) (k : ℕ) :
    |staticCoord β z ^ k - retainedCoord β z ^ k| ≤ 2*k/(n+1) := by
  induction k with
  | zero => simp
  | succ k h =>
    let x := staticCoord β z
    let y := retainedCoord β z
    rw [show x^(k+1)-y^(k+1) = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ]
    have a := (mul_le_of_le_one_right (abs_nonneg (x^k-y^k)) (static_abs β z)).trans h
    have b := (mul_le_of_le_one_left (abs_nonneg (x-y)) (pow_le_one₀ (n:=k) (abs_nonneg _) (retained_abs β z))).trans
      (coordinate_step hn β z)
    exact (add_le_add a b).trans_eq (by ring)

-- REPORTS
end SK
end
end
#check SK.retained_abs
#print axioms SK.retained_abs
#check SK.enlarged_overlap
#print axioms SK.enlarged_overlap
#check SK.coordinate_step
#print axioms SK.coordinate_step
#check SK.coordinate_power
#print axioms SK.coordinate_power
