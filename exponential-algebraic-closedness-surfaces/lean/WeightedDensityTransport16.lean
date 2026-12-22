module
public import WeightedDensityEquality15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def rnWeight (μ ρ:Measure (Vec n)) (x:Vec n):ℝ:=(μ.rnDeriv ρ x).toReal

theorem locally_rn_mul (μ ρ:Measure (Vec n)) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ac:μ≪ρ) (f:Vec n→ℂ) (li:LocallyIntegrable f μ):
    LocallyIntegrable (fun x=>(rnWeight μ ρ x:ℂ)*f x) ρ:=by
  apply locallyIntegrable_iff.mpr;intro K ck
  have h:=li.integrableOn_isCompact ck
  rw [←Measure.withDensity_rnDeriv_eq _ _ ac, IntegrableOn,restrict_withDensity ck.measurableSet,
    integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv μ ρ)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ρ))] at h
  exact h

theorem rn_test (μ ρ:Measure (Vec n)) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ac:μ≪ρ) (f:Vec n→ℂ) (g:Vec n→ℂ):
    (∫x,g x*((rnWeight μ ρ x:ℂ)*f x) ∂ρ)=∫x,g x*f x ∂μ:=by
  convert integral_rnDeriv_smul (f:=fun x=>g x*f x) ac using 1
  congr 1;funext x;simp only [rnWeight,Complex.real_smul];ring

/-- A tested covariance law differentiates with respect to μ+D_*μ, without
assuming an invariant reference measure. Valid even for a complex entry. -/
theorem density_transport (μ:Measure (Vec n)) [IsFiniteMeasure μ]
    (D:Vec n ≃ₜ Vec n) (M:Vec n→ℂ) (L:LocallyIntegrable M μ) (lam:ℂ)
    (tests:∀g:C_c(Vec n,ℝ), (∫x,(g x:ℂ)*M x ∂μ)=lam*∫x,(g (D x):ℂ)*M x ∂μ):
    let ν:=μ.map D
    let ρ:=μ+ν
    ∀ᵐ x ∂ρ,(rnWeight μ ρ x:ℂ)*M x=lam*((rnWeight ν ρ x:ℂ)*M (D.symm x)):=by
  let ν:=μ.map D
  let ρ:=μ+ν
  have a:μ≪ρ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have b:ν≪ρ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  haveI :IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure (μ.map D))
  haveI :IsFiniteMeasure ρ:=inferInstanceAs (IsFiniteMeasure (μ+ν))
  have li:LocallyIntegrable (fun x=>M (D.symm x)) ν:=by
    apply locallyIntegrable_iff.mpr;intro K ck
    apply (integrableOn_map_equiv D.toMeasurableEquiv).mpr
    simpa [Function.comp_def] using L.integrableOn_isCompact (D.isCompact_preimage.mpr ck)
  apply ae_complex_of_cc ρ (locally_rn_mul _ _ a M L) ((locally_rn_mul _ _ b _ li).smul lam)
  intro g
  change (∫x,(g x:ℂ)*(_*M x) ∂ρ)=∫x,(g x:ℂ)*(lam*(_*M (D.symm x))) ∂ρ
  rw [rn_test _ _ a,tests]
  have eq (x:Vec n):(g x:ℂ)*(lam*((rnWeight ν ρ x:ℂ)*M (D.symm x)))=
      lam*((g x:ℂ)*((rnWeight ν ρ x:ℂ)*M (D.symm x))):=by ring
  simp_rw [eq];rw [integral_const_mul,rn_test _ _ b]
  change _=lam*∫x,(g x:ℂ)*M (D.symm x) ∂μ.map D.toMeasurableEquiv
  rw [integral_map_equiv];simp
end EAC.ResultI.Weighted15
end
