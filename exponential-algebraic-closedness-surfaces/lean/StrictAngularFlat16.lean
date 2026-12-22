module
public import StrictPhysicalFlat16
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
theorem flat_angular_null (μ:Measure (Vec (n+1)))(U:Vec (n+1)→ℝ)(β edge:ℝ)
    (Z:Vec (n+1)→ℝ×ℝ)(Y:Vec (n+1)→ℝ)(um:AEMeasurable U μ)(my:Measurable Y)
    (zero:∀ᵐx ∂posMeasure μ U,Z x∈shellCell→Y x<edge→U x=0):
    shellAngularMeasure (posMeasure μ U) β Z Y (Iio edge)=0:=by
  let ν:=posMeasure μ U
  have no:∀ᵐx ∂ν,U x≠0:=by
    apply (ae_withDensity_iff' (ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable um)).2
    exact ae_of_all _ fun x hx h=>hx (by simp [h])
  rw [shellAngularMeasure,Measure.map_apply my measurableSet_Iio,withDensity_apply _ (my measurableSet_Iio)]
  calc
    _=∫⁻ _ in Y ⁻¹' Iio edge,(0:ℝ≥0∞) ∂ν:=by
      apply setLIntegral_congr_fun_ae (my measurableSet_Iio)
      filter_upwards [no,zero] with x hn hz
      intro hy;exact indicator_of_notMem (fun h=>hn (hz h hy)) _
    _=0:=by simp
/-- Specialization to the true diagonal supports. Only the RESTRICTED
off-wall diagonal measures are involved. Their wall directions can be
arbitrary finite unions of nonzero weighted orbits. -/
theorem finite_rays_flat (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)
    (ν:Fin (n+1)→Measure (Vec (n+1)))(T:Set (Vec n))(fin:T.Finite)
    (rays:∀i,∀x∈(ν i).support,timeIm x=0→tailVec x≠0→tailVec x∈weightedSat w T):
    ∃p:ℕ,∃ε:ℝ,0<ε ∧ ∀shift:ℝ,∃edge:ℝ,
      let s:=spatialRadius e (p:ℂ) ε a L shift
      let Y:=shellY s (logLinear timeIm)
      ∀(μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(β:ℝ),
       AEMeasurable (shellLevi M s) μ→Measurable Y→
       (∀ᵐx ∂posMeasure μ (shellLevi M s),x∈goodCylinder n ∧ ∃i,x∈(ν i).support)→
       shellAngularMeasure (posMeasure μ (shellLevi M s)) β (shellZ s timeReal) Y (Iio edge)=0:=by
  let D:=⋃i,(ν i).support
  have dc:IsClosed D:=isClosed_iUnion_of_finite (fun i=>(ν i).isClosed_support)
  obtain ⟨p,ε,ep,fl⟩:=physical_flatness w e a L ap lp deg D dc T fin (fun x hx xt xn=>by
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx;exact rays i x hi xt xn)
  refine ⟨p,ε,ep,?_⟩;intro shift;obtain ⟨edge,pro⟩:=fl shift;refine ⟨edge,?_⟩
  intro s Y μ M β um my ae
  apply flat_angular_null μ _ β edge _ _ um my
  filter_upwards [ae] with x hx
  obtain ⟨i,hi⟩:=hx.2;exact pro M x (Set.mem_iUnion.mpr ⟨i,hi⟩) hx.1
end EAC.ResultI.Weighted15.Shell16
end
