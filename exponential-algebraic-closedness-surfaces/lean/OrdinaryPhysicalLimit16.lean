module
public import OrdinaryHomogeneousLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Weighted15 Normal14 Density
variable {n d N:ℕ}{W:Set (Point n)}{L:Layout W d}{S:Set (Vec N)}{π:Vec N→L[ℂ]Vec 3}
/-- The actual finite ordinary coefficient bank has a common homogeneous
log-average realization for arbitrary normal and residual frames. All
polarizations may choose the *same* U. -/
theorem Catalogue.physical_limit (C:Catalogue L)(pr:ClosedPrime S)(dim:¬AtLeast S id 4)
    (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(B:TraceBank S π)
    (Q:Occupied C.occ→WeightCone n→L[ℝ]ℝ×ℝ)(H:Vec N→L[ℂ]Vec n)(P:Occupied C.occ→Vec N→L[ℂ]Vec 3)
    (normals:∀i x,((P i x 1).im,(P i x 2).im)=Q i (realVector (H x)))(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    ∃ν:Measure (Vec N),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
    (∀g:C_c(Vec N,ℝ),Tendsto (fun k:ℕ=>logMean (fun t=>∫x,g x ∂C.component B Q H P (Real.exp (-t))) (k+1)) U (𝓝 (∫x,g x ∂ν))) ∧
    ∀g:C_c(Vec N,ℝ),∀a:ℝ,0<a→(∫x,g x ∂ν)=a^4*(∫x,g ((a:ℂ) • x) ∂ν):=by
  apply homogeneous_measure U late (C.component B Q H P) 4
  · intro K kc
    choose c fin bd using fun i=>C.actual_local_mass i (Q i) pr dim B H (P i) (normals i) K kc
    refine ⟨∑i,c i,ENNReal.sum_ne_top.mpr (fun i _=>fin i),fun ε ep=>?_⟩
    unfold Catalogue.component;rw [Measure.coe_finsetSum,Finset.sum_apply]
    exact Finset.sum_le_sum (fun i _=>bd i ε ep)
  · intro a ap ε ep g
    have eq:=C.test_dilate B Q H P ε a ap cone g g.continuous
    have deg:a^(2*3)/a^2=a^4:=by field_simp
    simpa only [deg,smul_eq_mul] using eq
end EAC.ResultI.StrictCone.Newton16
end
