module
public import StrictOrdinaryEntries16
public import WeightedPhysicalEvidence16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16
/-- The physical positive-energy packet constructed from failure of ordinary
contact is impossible, in every ambient dimension. All angular Stokes,
regularity, support, local finiteness and covariance conditions have been
discharged against its actual fields. -/
theorem ordinary_shell_impossible (n:ℕ):¬Nonempty (OrdinaryShellInputs n):=by
  rintro ⟨Q⟩
  letI:IsFiniteMeasure Q.μ:=Q.finite
  apply reject_ordinary_shell Q
  intro p ε ep shift
  apply (ordinary_entries Q p ep shift).physical_evidence Q.good Q.loc Q.gram
  · apply Q.energy.congr
    filter_upwards [Q.diag 0] with x hx;rw [hx,Complex.ofReal_re]
  · intro H hc
    obtain ⟨N,hn⟩:=hc.exists_bound_of_continuousOn (f:=fun x:Vec n=>x) continuous_id.continuousOn
    obtain ⟨c,cp,bd⟩:=Q.growth
    refine ⟨c*N,?_⟩
    filter_upwards [Measure.support_mem_ae (μ:=Q.μ)] with x hx
    intro spatial
    exact (bd x hx).trans (mul_le_mul_of_nonneg_left (hn _ spatial) cp)
end EAC.ResultI.Weighted15.Shell16
end
