module
public import StrictAngularPSD16
public import WeightedShellAngular16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
theorem hermitian_meas (M:Fin n→Fin n→Vec n→ℂ)(mm:∀i j,Measurable (M i j))(s l:Vec n→ℝ):
    Measurable (HermitianPair M s l):=
  realContract_meas _ _ (fun i j=>(measurable_dz16 i (lift s)).mul (Complex.continuous_conj.measurable.comp (measurable_dz16 j (lift l)))) mm
theorem curvature_meas (M:Fin n→Fin n→Vec n→ℂ)(mm:∀i j,Measurable (M i j))(s:Vec n→ℝ):Measurable (shellLevi M s):=
  realContract_meas _ _ (fun i j=>measurable_dz16 i (db j (lift s))) mm
theorem angularSix_psd (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(mm:∀i j,Measurable (M i j))
    (s b l:Vec (n+1)→ℝ)(β:ℝ)(mz:Measurable (shellZ s b))(my:Measurable (shellY s l))
    (ps:∀ᵐx ∂μ,∀u,PositiveValue (rowForm (fun i j=>M i j x) u u))
    [∀i,IsFiniteMeasure (angularSix μ M s b l β i)](q:ℚ)(S:Set ℝ)(hs:MeasurableSet S):
    let σ:=angularSix μ M s b l β
    0≤(q:ℝ)^2*(σ 0).real S+2*q*((σ 1).real S-(σ 2).real S)+(σ 3).real S:=by
  intro σ
  apply true_angular_psd μ M s l β (shellZ s b) (shellY s l) mz my ps _ _ _ rfl rfl rfl
       (hermitian_meas M mm s s).aemeasurable (hermitian_meas M mm l s).aemeasurable (hermitian_meas M mm l l).aemeasurable S hs q _ rfl
  · exact measure_lt_top (σ 0) S
  · exact measure_lt_top (σ 1) S
  · exact measure_lt_top (σ 2) S
  · exact measure_lt_top (σ 3) S
/-- The unbundled physical contraction and its canonical angular measure
do not vanish together by assumption: this follows from equality of the joint
law (or equivalently the preceding Haar factorization). -/
structure Evidence (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)
    (s b l:Vec (n+1)→ℝ)(β:ℝ):Prop where
  finite:∀i,IsFiniteMeasure (angularSix μ M s b l β i)
  law:ContractionLaws μ M s b l β (angularSix μ M s b l β)
  mz:Measurable (shellZ s b)
  my:Measurable (shellY s l)
  joint:(posMeasure μ (HermitianPair M l l)).map (fun x=>(shellZ s b x,shellY s l x))=
    (volume.withDensity (shellDensity β)).prod (angleOf μ s b l β (HermitianPair M l l))
end EAC.ResultI.Weighted15.Shell16
end
