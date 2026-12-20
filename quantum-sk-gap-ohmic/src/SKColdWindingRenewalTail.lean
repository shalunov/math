module
public import SKColdWindingConvolution
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Winding

private theorem geom_shift (A ρ : ℝ≥0∞) (j : ℕ) :
    (∑' n : ℕ,A*ρ^(n+j))=A*ρ^j*(1-ρ)⁻¹ := by
  calc
    (∑' n : ℕ,A*ρ^(n+j)) = ∑' n : ℕ,(A*ρ^j)*ρ^n := by
      apply tsum_congr
      intro n
      rw [pow_add]
      ac_rfl
    _ = (A*ρ^j)*(∑' n : ℕ,ρ^n) := ENNReal.tsum_mul_left
    _ = _ := by rw [ENNReal.tsum_geometric]

private theorem finiteHead_uniform {h R : ℝ} (hR : 0≤R) (F P : ℤ → ℝ≥0∞)
    (hP : mass P≤1) {j n : ℕ} (hnj : n≤j) :
    tail h (((j:ℝ)+1)*R) (convolutionSteps F P n) ≤
      tail h R F+(j:ℝ≥0∞)*(mass F*tail h R P) := by
  have hc : (n:ℝ)≤(j:ℝ) := Nat.cast_le.mpr hnj
  have ha : ((n:ℝ)+1)*R≤((j:ℝ)+1)*R :=
    mul_le_mul_of_nonneg_right (add_le_add hc le_rfl) hR
  exact (tail_mono_radius ha _).trans ((finiteHead_tail hR F P hP n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnj) zero_le)))

private theorem split_ennreal_nat (u : ℕ → ℝ≥0∞) (j : ℕ) :
    (∑ n ∈ range j,u n)+(∑' n : ℕ,u (n+j))=(∑' n : ℕ,u n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (∑' n : ℕ,u (n+j)) = u j + ∑' n : ℕ,u (n+(j+1)) := by
      calc
        _ = u (0+j)+(∑' n : ℕ,u (n+1+j)) :=
          tsum_eq_zero_add' (f := fun n : ℕ => u (n+j)) ENNReal.summable
        _ = _ := by simp only [zero_add,Nat.add_assoc,Nat.add_comm 1 j]
    rw [Finset.sum_range_succ,add_assoc,←hs,ih]

attribute [local irreducible] tail convolutionSteps renewalKernel mass

set_option maxHeartbeats 260000 in
/-- The actual finite-head and geometric-tail estimate. F and P are
h-scaled, and ρ is a common upper bound on the actual P mass. -/
theorem renewalTail_bound {h R : ℝ} (hR : 0≤R) (F P : ℤ → ℝ≥0∞) (j : ℕ)
    {ρ : ℝ≥0∞} (hP : mass P≤ρ) (hρ : ρ≤1) :
    tail h (((j:ℝ)+1)*R) (renewalKernel F P) ≤
      (j:ℝ≥0∞)*(tail h R F +(j:ℝ≥0∞)*(mass F*tail h R P))+
      mass F*ρ^j*(1-ρ)⁻¹ := by
  let u := fun n : ℕ => tail h (((j:ℝ)+1)*R) (convolutionSteps F P n)
  let C := tail h R F +(j:ℝ≥0∞)*(mass F*tail h R P)
  have hH : (∑ n ∈ range j,u n) ≤ (j:ℝ≥0∞)*C := by
    calc
      (∑ n ∈ range j,u n) ≤ ∑ _n ∈ range j,C :=
        Finset.sum_le_sum fun n hn => finiteHead_uniform hR F P (hP.trans hρ)
          (Finset.mem_range.mp hn).le
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hT : (∑' n : ℕ,u (n+j)) ≤ mass F*ρ^j*(1-ρ)⁻¹ := by
    refine (show (∑' n : ℕ,u (n+j)) ≤ ∑' n : ℕ,mass F*ρ^(n+j) from
      ENNReal.tsum_le_tsum fun n => ?_).trans_eq (geom_shift (mass F) ρ j)
    have hd : mass (convolutionSteps F P (n+j)) ≤ mass F*ρ^(n+j) := by
      rw [mass_convolutionSteps]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hP _) zero_le
    exact (tail_le_mass h (((j:ℝ)+1)*R) (convolutionSteps F P (n+j))).trans hd
  have hu : (∑ n ∈ range j,u n)+(∑' n : ℕ,u (n+j))=(∑' n : ℕ,u n) :=
    split_ennreal_nat u j
  calc
    tail h (((j:ℝ)+1)*R) (renewalKernel F P) = ∑' n : ℕ,u n := tail_renewalKernel _ _ _ _
    _ = (∑ n ∈ range j,u n)+(∑' n : ℕ,u (n+j)) := hu.symm
    _ ≤ _ := add_le_add hH hT

end SKCold.Winding
end

#print axioms SKCold.Winding.renewalTail_bound
