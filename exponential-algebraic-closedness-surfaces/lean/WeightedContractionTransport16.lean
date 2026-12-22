module
public import WeightedSignedTransport16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def realContract (G M:Fin n→Fin n→Vec n→ℂ) (x:Vec n):ℝ:=(∑i,∑j,G i j x * M i j x).re

theorem ae_if_rn (μ ρ:Measure (Vec n)) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (ac:μ≪ρ)
    {P:Vec n→Prop} (h:∀ᵐ x ∂μ,P x):∀ᵐ x ∂ρ,rnWeight μ ρ x≠0→P x:=by
  rw [←Measure.withDensity_rnDeriv_eq μ ρ ac,ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at h
  filter_upwards [h] with x hx hn
  apply hx;intro hzero;apply hn;simp [rnWeight,hzero]

/-- Transport of a signed contraction of an entire matrix current. The
coefficient law is needed only at actual source points a.e.; in particular
nothing is assumed on the singular vertex, the discarded wall, nor where
the transported reference measure vanishes. -/
theorem contraction_transport (μ:Measure (Vec n)) [IsFiniteMeasure μ] (D:Vec n ≃ₜ Vec n)
    (G M:Fin n→Fin n→Vec n→ℂ) (li:∀i j,LocallyIntegrable (M i j) μ)
    (meas:Measurable (realContract G M)) (lam:Fin n→Fin n→ℂ) (q:ℝ) (qp:0≤q)
    (laws:∀i j,∀g:C_c(Vec n,ℝ), (∫x,(g x:ℂ)*M i j x ∂μ)=lam i j*∫x,(g (D x):ℂ)*M i j x ∂μ)
    (gcov:∀ᵐ x ∂μ,∀i j,(q:ℂ)*G i j (D x)*lam i j=G i j x):
    (posMeasure μ (realContract G M)).map D=ENNReal.ofReal q • posMeasure μ (realContract G M) ∧
    (posMeasure μ (-(realContract G M))).map D=ENNReal.ofReal q • posMeasure μ (-(realContract G M)):=by
  let ν:=μ.map D
  let ρ:=μ+ν
  have b:ν≪ρ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hp:∀ᵐ x ∂ν,∀i j,(q:ℂ)*G i j x*lam i j=G i j (D.symm x):=by
    apply (D.toMeasurableEquiv.measurableEmbedding.ae_map_iff).mpr
    simpa using gcov
  have entry i j:∀ᵐ x ∂ρ,(rnWeight μ ρ x:ℂ)*M i j x=lam i j*((rnWeight ν ρ x:ℂ)*M i j (D.symm x)):=
    density_transport _ D _ (li i j) _ (laws i j)
  apply pos_transport _ _ _ meas _ qp
  filter_upwards [ae_if_rn ν ρ b hp,ae_all_iff.mpr fun i=>ae_all_iff.mpr (entry i)] with x coeff mat
  let v:=rnWeight ν ρ x
  let u:=rnWeight μ ρ x
  have term (i j):(v:ℂ)*(G i j (D.symm x)*M i j (D.symm x))=(q:ℂ)*(u*(G i j x*M i j x)):=by
    calc
      _ = ((q:ℂ)*G i j x*lam i j)*((v:ℂ)*M i j (D.symm x)):=by
        by_cases nv:v=0
        · simp [nv]
        · rw [coeff nv i j];ring
      _ = (q:ℂ)*G i j x*((u:ℂ)*M i j x):=by rw [mat i j];ring
      _ = _:=by ring
  have eqc:(v:ℂ)*(∑i,∑j,G i j (D.symm x)*M i j (D.symm x))=
      (q:ℂ)*((u:ℂ)*(∑i,∑j,G i j x*M i j x)):=by
    simp only [Finset.mul_sum,term]
  simpa only [realContract,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re eqc
end EAC.ResultI.Weighted15
end
