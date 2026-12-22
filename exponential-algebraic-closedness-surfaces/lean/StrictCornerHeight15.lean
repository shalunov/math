module
public import StrictNormalCofactor15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}
def logProduct (z : Vec d) : ℝ := ∏ k, (1+|Real.log ‖z k‖|)

theorem logProduct_one (z : Vec d) : 1 ≤ logProduct z :=
  Finset.one_le_prod₀ (fun i _ => by linarith [abs_nonneg (Real.log ‖z i‖)])

theorem logProduct_coord (z : Vec d) (j : Fin d) : |Real.log ‖z j‖| ≤ logProduct z := by
  let f (i : Fin d) := 1+|Real.log ‖z i‖|
  have h : (∏ i ∈ ({j}: Finset (Fin d)), f i) ≤ ∏ i, f i :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ => by dsimp [f]; positivity) (fun i _ _ => by dsimp [f]; linarith [abs_nonneg (Real.log ‖z i‖)])
  simpa [f,logProduct] using (show |Real.log ‖z j‖| ≤ ∏ i, f i from
    (show |Real.log ‖z j‖| ≤ f j from by dsimp [f]; linarith).trans (by simpa using h))

/-- The single-valued logarithmic height near a true monomial crossing grows
at most by one logarithm per coordinate, even with poles of mixed sign. -/
theorem chart_height_bound (P : Fin n → ℂ) (C : Rows n d) (u : Fin n → Vec d → ℂ)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 (0 : Vec d), Torus z →
        ‖logHeight P (chartMonomial C u) z‖ ≤ K * logProduct z := by
  let A (i : Fin n) := |Real.log ‖u i 0‖|+1
  let q (i : Fin n) := ∑ j, |(C i j : ℝ)|
  let K := ∑ i, ‖2*P i‖*(A i+q i)
  have hp : ∀ᶠ z in 𝓝 (0 : Vec d), ∀ i, |Real.log ‖u i z‖| < A i := by
    apply eventually_all.mpr
    intro i
    apply ((analytic_log_norm (an i) (nz i)).continuousAt.abs).eventually_lt continuousAt_const
    dsimp [A]; linarith
  have nz' := eventually_all.mpr (fun i => (an i).continuousAt.tendsto.eventually_ne (nz i))
  refine ⟨K,Finset.sum_nonneg (fun i _ => by dsimp [A,q]; positivity),?_⟩
  filter_upwards [hp,nz'] with z hz nu ht
  have pos : 0 ≤ logProduct z := zero_le_one.trans (logProduct_one z)
  have h (i) : |Real.log ‖chartMonomial C u i z‖| ≤ (A i+q i) * logProduct z := by
    rw [chartMonomial,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (nu i))
      (norm_ne_zero_iff.mpr (mon_torus C ht i))]
    change |Real.log ‖u i z‖ + Real.log ‖chi (C i) z‖| ≤ _
    rw [log_chi _ _ ht,add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · exact (hz i).le.trans (le_mul_of_one_le_right (by dsimp [A]; positivity) (logProduct_one z))
    · calc
        |wt (C i) (logvec z)| ≤ ∑ j, |(C i j : ℝ) * Real.log ‖z j‖| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(C i j : ℝ)| * logProduct z := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]; gcongr; exact logProduct_coord z j
        _ = q i * logProduct z := (Finset.sum_mul ..).symm
  calc
    ‖logHeight P (chartMonomial C u) z‖ ≤ ∑ i, ‖(2*P i) * (Real.log ‖chartMonomial C u i z‖ : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖2*P i‖ * (A i+q i)) * logProduct z := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ = K * logProduct z := (Finset.sum_mul ..).symm

end EAC.ResultI.StrictCone
end
