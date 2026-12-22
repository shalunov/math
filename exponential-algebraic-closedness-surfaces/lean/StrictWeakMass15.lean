module
public import StrictFluxRegularity15
public import StrictWeakWirtinger15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory Measure
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ} {μ : Measure (Vec d)} [IsAddHaarMeasure μ]

/-- All weights are honest compact tests; the coordinates may be singular even
arbitrarily far outside their support. The positive mass is exactly the signed
sum of fluxes paired against derivatives of the test. -/
theorem log_volume_weak_mass (P : Matrix (Fin (r+1)) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (v : Fin (r+1) → Vec d) (ψ : Vec d → ℂ)
    (t : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ)
    (an : ∀ x ∈ tsupport ψ, ∀ i, AnalyticAt ℂ (g i) x)
    (nz : ∀ x ∈ tsupport ψ, ∀ i, g i x ≠ 0) :
    ∫ x, ψ x * (‖invariantForm P g x v‖^2 : ℝ) ∂μ =
      -∑ j, (-1 : ℂ)^j.val * ∫ x, dZ ψ x (v j) * cofactorFlux P g v j x ∂μ := by
  let B (j : Fin (r+1)) := cofactorFlux P g v j
  have reg (j x) (hx : x ∈ tsupport ψ) : ContDiffAt ℝ 1 (B j) x :=
    (analytic_cofactor_flux P g v j x (an x hx) (nz x hx)).contDiffAt
  have it (j) : Integrable (fun x => ψ x * dZ (B j) x (v j)) μ := by
    apply compact_integrable_mul_local hψ.continuous t
    intro x hx
    have c := (reg j x hx).continuousAt_fderiv (by simp)
    exact ((c.clm_apply continuousAt_const).sub
      (continuousAt_const.mul (c.clm_apply continuousAt_const))).div_const 2
  have eq (x) : ψ x * ((‖invariantForm P g x v‖^2 : ℝ) : ℂ) =
      ∑ j, (-1 : ℂ)^j.val * (ψ x * dZ (B j) x (v j)) := by
    by_cases hx : x ∈ tsupport ψ
    · rw [← volume_flux_identity P g v x (an x hx) (nz x hx),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; dsimp [B]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [eq]
  rw [integral_finsetSum Finset.univ (fun i _ => (it i).const_mul ((-1 : ℂ)^i.val))]
  simp_rw [integral_const_mul,compact_wirtinger_parts ψ _ _ t hψ (reg _)]
  simp [B,Finset.sum_neg_distrib]

end EAC.ResultI.StrictCone
end
