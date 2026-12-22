module
public import WeightedRowRestrict15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

private theorem ratio_bound {u v e d:ℝ} (up:0≤u) (vp:0≤v) (ep:0≤e) (dp:0≤d) (h:v^2≤e*d):
    v/u≤e/u^2+d:=by
  rcases eq_or_lt_of_le up with rfl|good
  · simpa using dp
  · have b:(v/u)^2≤(e/u^2)*d:=by
      rw [div_pow, div_mul_eq_mul_div];exact div_le_div_of_nonneg_right h (sq_nonneg u)
    have p:0≤e/u^2:=div_nonneg ep (sq_nonneg _)
    have s:0≤v/u:=div_nonneg vp up
    apply (sq_le_sq₀ s (add_nonneg p dp)).mp
    nlinarith [sq_nonneg (e/u^2-d),mul_nonneg p dp]

/-- Removing the whole real-time wall preserves weak closedness of an arbitrary
positive current row, even if the original measure charges the wall. -/
theorem row_restrict_of_energy (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (E D:Vec (n+1)→ℝ) (dli:LocallyIntegrable D μ) (energy:LocallyIntegrable (fun x=>E x/|timeIm x|^2) μ)
    (psd:∀ᵐ x ∂μ,0≤E x ∧ 0≤D x ∧ ‖J 0 x‖^2≤E x*D x):
    RowClosed (μ.restrict {x|timeIm x≠0}) J:=by
  apply row_restrict_of_gradient μ J li cl
  apply locallyIntegrable_iff.mpr
  intro K ck
  have b:= (energy.integrableOn_isCompact ck).add (dli.integrableOn_isCompact ck)
  have me:AEStronglyMeasurable (fun x=>‖J 0 x‖/|timeIm x|) μ:=((li 0).aestronglyMeasurable.norm.aemeasurable.div timeIm.continuous.abs.measurable.aemeasurable).aestronglyMeasurable
  apply b.mono' me.restrict
  filter_upwards [ae_restrict_of_ae psd] with x h
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
  exact ratio_bound (abs_nonneg _) (norm_nonneg _) h.1 h.2.1 h.2.2
end EAC.ResultI.Weighted15
end
