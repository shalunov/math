module
public import StrictOrdinaryCoefficient16
public import OrdinaryComplexNormals16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density Weighted15
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d} {X:Set (Vec n)} {π:Vec n→Vec 2}

def Catalogue.positiveTerm (C:Catalogue L)(A:Rows 2 n)(B:TraceBank X π)(i:Occupied C.occ)(ε:ℝ):Measure (Vec n):=
  B.graphMeasure (fun χ t=>ENNReal.ofReal (C.coefficient i (quotientMap L.frame i.val.2.val (rowMap (A 0)) (rowMap (A 1))) ε (realVector (χ t)))*
    detDensity ((cx (projected A L.frame i.val.2.val))∘χ) t^2)
def Catalogue.positiveMeasure (C:Catalogue L)(A:Rows 2 n)(B:TraceBank X π)(ε:ℝ):Measure (Vec n):=
  ∑i:Occupied C.occ,C.positiveTerm A B i ε

theorem Catalogue.positiveTerm_vanish (C:Catalogue L)(M:Model W e)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X)(B:TraceBank X π)(i:Occupied C.occ):
    Tendsto (fun ε=>C.positiveTerm A B i ε K) (𝓝[>]0) (𝓝 0):=by
  obtain ⟨N,ni,pl,T,fac⟩:=complex_factor_projected L A kf kp i.val.2.property
  unfold positiveTerm;rw [fac]
  have eq:(integralRows N).toContinuousLinearMap=addMap N:=by exact funext (fun x=>integralRows_apply ..)
  simpa only [ContinuousLinearMap.coe_comp,Function.comp_assoc,eq] using C.actual_undisplaced M ih i hx dim conic no N ni pl K kc kx B T _ (quotient_kernel L A kf kp i.val.2.property).le

theorem Catalogue.positiveMeasure_vanish (C:Catalogue L)(M:Model W e)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X)(B:TraceBank X π):
    Tendsto (fun ε=>C.positiveMeasure A B ε K) (𝓝[>]0) (𝓝 0):=by
  have h:=tendsto_finsetSum Finset.univ (fun i _=>C.positiveTerm_vanish M ih hx dim conic no A kf kp K kc kx B i)
  simpa only [Catalogue.positiveMeasure,Measure.finsetSum_apply,Finset.sum_const_zero] using h
end EAC.ResultI.StrictCone.Newton16
end
