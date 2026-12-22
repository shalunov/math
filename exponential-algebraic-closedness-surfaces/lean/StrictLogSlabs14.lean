module
public import StrictPrescribedLogs14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone

/-- In a finite complex cancellation, the top two logarithmic magnitudes
differ by at most log(cardinality); phases and coefficients are unrestricted. -/
theorem quantitative_tie {J : Type} [Fintype J] [Nonempty J] (F : J → ℂ)
    (nz : ∀ j, F j ≠ 0) (zero : ∑ j, F j = 0) :
    ∃ i j, i ≠ j ∧ |Real.log ‖F i‖ - Real.log ‖F j‖| ≤ Real.log (Fintype.card J) := by
  classical
  obtain ⟨i,_,imax⟩ := (Finset.univ : Finset J).exists_max_image (fun j => ‖F j‖) Finset.univ_nonempty
  let S := Finset.univ.erase i
  have Z : (∑ j ∈ S, F j) + F i = 0 := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans zero
  have ne : S.Nonempty := by
    by_contra! e
    exact nz i (by simpa [e] using Z)
  obtain ⟨j,hj,jmax⟩ := S.exists_max_image (fun j => ‖F j‖) ne
  have hnorm : ‖F i‖ ≤ (Fintype.card J:ℝ) * ‖F j‖ := calc
    _ = ‖-∑ j ∈ S, F j‖ := by congr 1; linear_combination Z
    _ ≤ ∑ j ∈ S, ‖F j‖ := by rw [norm_neg]; exact norm_sum_le ..
    _ ≤ ∑ _ ∈ S, ‖F j‖ := Finset.sum_le_sum (fun k hk => jmax k hk)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) (norm_nonneg _)
  have hlog := Real.log_le_log (norm_pos_iff.mpr (nz i)) hnorm
  rw [Real.log_mul (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card J:ℝ) ≠ 0)
    (norm_ne_zero_iff.mpr (nz j))] at hlog
  refine ⟨i,j,(Finset.ne_of_mem_erase hj).symm,?_⟩
  have hle := Real.log_le_log (norm_pos_iff.mpr (nz j)) (imax j (Finset.mem_univ _))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

def monWeight {d : ℕ} (m : Fin d →₀ ℕ) (z : Fin d → ℝ) : ℝ :=
  ∑ i, (m i : ℝ)*z i

/-- A polynomial relation gives a *fixed-width* family of affine slabs in
actual log coordinates, rather than only equations on a subsequential limit. -/
theorem polynomial_slab {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (hn : P ≠ 0)
    (z : Vec d) (hz : Torus z) (eq : eval z P = 0) :
    ∃ a ∈ P.support, ∃ b ∈ P.support, a ≠ b ∧
      |(Real.log ‖P.coeff a‖ + monWeight a (logvec z)) -
       (Real.log ‖P.coeff b‖ + monWeight b (logvec z))| ≤ Real.log P.support.card := by
  classical
  let J := ↥P.support
  have : Nonempty J := (support_nonempty.mpr hn).to_subtype
  let F (a : J) := P.coeff a.val * ∏ i, z i ^ (a.val i)
  have pn (a : J) : P.coeff a.val ≠ 0 := mem_support_iff.mp a.2
  have nz (a : J) : F a ≠ 0 := mul_ne_zero (pn a) (Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hz i)))
  have sum0 : ∑ a, F a = 0 := by
    rw [MvPolynomial.eval_eq'] at eq
    exact (Finset.sum_coe_sort P.support _).trans eq
  have log (a : J) : Real.log ‖F a‖ = Real.log ‖P.coeff a.val‖ + monWeight a.val (logvec z) := by
    rw [show ‖F a‖ = ‖P.coeff a.val‖ * (∏ i, ‖z i ^ a.val i‖) by simp [F,norm_prod],
      Real.log_mul (norm_ne_zero_iff.mpr (pn a))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr (pow_ne_zero _ (hz i)))),
      Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (pow_ne_zero _ (hz i)))]
    simp [monWeight,logvec,norm_pow,Real.log_pow]
  obtain ⟨a,b,hab,hb⟩ := quantitative_tie F nz sum0
  exact ⟨a.val,a.2,b.val,b.2,fun e => hab (Subtype.ext e),by simpa [log,J] using hb⟩

end EAC.ResultI.StrictCone
end
