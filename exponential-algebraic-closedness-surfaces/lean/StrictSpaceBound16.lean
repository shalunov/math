module
public import StrictSpaceTrace16
public import StrictUndisplacedLimit16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {n d e:ℕ} {W:Set (Point n)}{L:Layout W d}
theorem space_bound {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3){π:Vec n→L[ℂ]Vec 2}(B:TraceBank S π)
    (C:Catalogue L)(m:Model W e)(A:Rows 2 n){ε:ℝ}(ep:0<ε)(f:Vec n→ℂ)(fc:Continuous f)(fs:HasCompactSupport f)
    {K:Set (Vec n)}(mk:MeasurableSet K)(off:∀x∉K,f x=0){M:ℝ}(ub:∀x,‖f x‖≤M):
    ‖spatialAction S π f (C.spaceF A ε realVector)‖ₑ≤(ENNReal.ofReal M*‖(4:ℂ)‖ₑ)*C.positiveMeasure A B ε K:=by
  rw [spatial_trace pr up π _ (C.spaceF_cont m A ep) f fc fs]
  let T:=fun (g:Vec 2→Vec n)(u:Vec 2)=>f (g u)*spatialDensity (C.spaceF A ε realVector) g u
  let N:=fun (i:Occupied C.occ)=>mask K (C.twoDensity A i ε)
  let c:=ENNReal.ofReal M*‖(4:ℂ)‖ₑ
  have bd (g u)(ag:AnalyticAt ℂ g u):‖T g u‖ₑ≤∑i,c*N i g u:=by
    by_cases yes:g u∈K
    · change ‖f (g u)*spatialDensity _ g u‖ₑ≤_
      rw [show spatialDensity _ g u=_ from space_diagonal C m A ep g u ag]
      simp only [N,mask,if_pos yes,←Finset.mul_sum,enorm_mul]
      rw [←mul_assoc]
      apply mul_le_mul'
      · change ‖f (g u)‖ₑ*‖(4:ℂ)‖ₑ≤ENNReal.ofReal M*‖(4:ℂ)‖ₑ
        exact mul_le_mul' (by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (ub _)) le_rfl
      · refine (enorm_sum_le ..).trans (Finset.sum_le_sum (fun i _=>?_))
        rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    · simp [T,off _ yes]
  have loc (i:Occupied C.occ)(u)(g h:Vec 2→Vec n)(eq:g=ᶠ[𝓝 u]h):C.twoDensity A i ε g u=C.twoDensity A i ε h u:=
    C.cylinderDensity_local i _ _ _ ε _ _ _ eq
  have me (D:TraceBank S π)(i:Occupied C.occ)(k)(j:D.J k):
      AEMeasurable (C.twoDensity A i ε (D.g k j)) (volume.restrict (D.part k)):=C.cylinderDensity_meas i _ _ _ ε D k j
  have am (i:Occupied C.occ):AEMeasurable (frameTrace S π (N i)) volume:=by
    apply frameTrace_meas
    · intro u g h eq;simp only [N,mask,eq.self_of_nhds,loc i u g h eq]
    · intro D k j;let a:D.Index:=⟨k,j⟩
      apply ((me D i k j).indicator (D.piece_meas mk a)).congr
      apply (ae_restrict_iff' (D.measurable k)).mpr (ae_of_all _ ?_);intro x hx
      by_cases hz:D.g k j x∈K <;>simp [N,TraceBank.piece,mask,a,hx,hz]
  have sf (i:Occupied C.occ):(∫⁻u,frameTrace S π (N i) u)=C.positiveTerm A B i ε K:=
    (B.graphMeasure_canonical _ (loc i) (me B i) _ mk).symm
  have cn:c≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (enorm_ne_top)
  calc ‖∫u,frameTrace S π T u‖ₑ ≤ ∫⁻u,‖frameTrace S π T u‖ₑ:=enorm_integral_le_lintegral_enorm ..
       _≤∫⁻u,∑i,c*frameTrace S π (N i) u:=lintegral_mono (trace_enorm_sum S π T N c bd)
       _=∑i,c*C.positiveTerm A B i ε K:=by
          have mm (i:Occupied C.occ):AEMeasurable (fun u=>c*frameTrace S π (N i) u) volume:=aemeasurable_const.mul (am i)
          rw [lintegral_finsetSum' Finset.univ (fun i _=>mm i)]
          simp only [lintegral_const_mul' c _ cn,sf]
       _=_:=by rw [Catalogue.positiveMeasure,Measure.finsetSum_apply,Finset.mul_sum]
end EAC.ResultI.StrictCone.Newton16
end
