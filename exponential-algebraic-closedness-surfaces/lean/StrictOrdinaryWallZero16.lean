module
public import StrictSpaceBound16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {n d e:ℕ} {W:Set (Point (n+1))}{L:Layout W d}{S:Set (Vec (n+1))}
def Catalogue.displacedField (C:Catalogue L)(A:Rows 2 (n+1))(v:Rate (n+1))(ε:ℝ):FourField ((n+1)+1):=
  ordinaryFour C (rowMap (A 0)) (rowMap (A 1)) (nrKernel ε) (fullKernel (n+1) ε) (timeShear v)
/-- Under absence of actual contact, not just separate pointwise slice
vanishing: the aggregate real-time trace tends to zero on *every* test by one
uniform compact spatial mass bound. -/
theorem Catalogue.real_time_vanish (C:Catalogue L)(m:Model W e)(ih:Fin d)
    (pr:ClosedPrime S)(up:¬AtLeast S id 3)(cone:∀x∈S,∀c:ℂ,c≠0→c • x∈S)(no:¬OrdinarySheet W S)
    {π:Vec (n+1)→L[ℂ]Vec 2}(B:TraceBank S π)(A:Rows 2 (n+1)){j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker)
    (v:Rate (n+1))(f:Vec ((n+1)+1)→ℂ)(fc:Continuous f)(fs:HasCompactSupport f):
    Tendsto (fun ε=>∫t:ℝ,roomFour S π (C.displacedField A v ε) f (t:ℂ)) (𝓝[>]0) (𝓝 0):=by
  let K: Set (Vec (n+1)):=((quarter (n+1)).symm∘tailVec) '' tsupport f
  have kc:IsCompact K:=fs.image ((quarter (n+1)).symm.continuous.comp (continuous_iff_continuousAt.mpr (fun y=>(tail_analytic y).continuousAt)))
  let J:Set ℝ:=(fun y:Vec ((n+1)+1)=>(y 0).re) '' tsupport f
  have jc:IsCompact J:=fs.image (Complex.continuous_re.comp (continuous_apply _))
  let g:=fun (t:ℝ)=>f∘timePair (t:ℂ)∘quarter (n+1)
  have gc(t):Continuous (g t):=fc.comp ((continuous_iff_continuousAt.mpr (fun z=>(timePair_analytic (analyticAt_const (v:=(t:ℂ))) (analyticAt_id (z:=z))).continuousAt)).comp (quarter _).continuous)
  have off (t x)(hx:x∉K):g t x=0:=by
    change f (timePair (t:ℂ) (quarter (n+1) x))=0
    apply image_eq_zero_of_notMem_tsupport;intro mem;apply hx
    exact ⟨timePair (t:ℂ) (quarter (n+1) x),mem,(quarter _).symm_apply_apply _⟩
  have gs t:HasCompactSupport (g t):=HasCompactSupport.of_support_subset_isCompact kc (fun x hx=>by_contra fun no=>hx (off t x no))
  have nt (t:ℝ)(ht:t∉J):g t=0:=by
    funext x;change f (timePair (t:ℂ) (quarter (n+1) x))=0;apply image_eq_zero_of_notMem_tsupport;intro mem;exact ht ⟨timePair (t:ℂ) (quarter (n+1) x),mem,rfl⟩
  obtain ⟨M,ub⟩:=fs.exists_bound_of_continuousOn fc.continuousOn
  let D:=max 0 M
  have bd t x:‖g t x‖≤D:=by
    let z:=timePair (t:ℂ) (quarter (n+1) x)
    change ‖f z‖≤D
    by_cases h:z∈tsupport f
    · exact (ub _ h).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero];exact le_max_left ..
  let c:=ENNReal.ofReal D*‖(4:ℂ)‖ₑ
  let μ:=fun ε=>C.positiveMeasure A B ε K
  have cut:=C.full_vanish m ih pr up cone no A jf jp K kc B
  have vl:Tendsto (fun ε=>(volume J*c)*μ ε) (𝓝[>]0) (𝓝 0):=by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=volume J*c) cut (Or.inr (ENNReal.mul_ne_top jc.measure_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)))
  apply tendsto_zero_iff_enorm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vl (Eventually.of_forall fun _=>by positivity)
  filter_upwards [self_mem_nhdsWithin] with ε ep
  change 0<ε at ep
  let H:=fun t:ℝ=>roomFour S π (C.displacedField A v ε) f (t:ℂ)
  have he t:H t=spatialAction S π (g t) (C.spaceF A ε realVector):=C.room_undisplaced m cone π A v f ep t
  calc ‖∫t,H t‖ₑ≤∫⁻t,‖H t‖ₑ:=enorm_integral_le_lintegral_enorm ..
       _≤∫⁻t,J.indicator (fun _=>c*μ ε) t:=by
         apply lintegral_mono;intro t;change ‖H t‖ₑ≤_;rw [he];by_cases ht:t∈J
         · rw [indicator_of_mem ht];exact space_bound pr up B C m A ep _ (gc t) (gs t) kc.isClosed.measurableSet (off t) (bd t)
         · rw [indicator_of_notMem ht,nt t ht];simp [spatialAction,cycleCoeff_zero]
       _=_:=by rw [lintegral_indicator jc.isClosed.measurableSet,setLIntegral_const];ring
/-- The original balanced ordinary fan, not two Newton potentials, has zero
unsmoothed absolute-wall Hessian in the width limit whenever the physical
ordinary sheet is absent. -/
theorem Catalogue.zero_wall (C:Catalogue L)(m:Model W e)(ih:Fin d)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) C.walls)
    (pr:ClosedPrime S)(up:¬AtLeast S id 3)(cone:∀x∈S,∀c:ℂ,c≠0→c • x∈S)(no:¬OrdinarySheet W S)
    {π:Vec (n+1)→L[ℂ]Vec 2}(B:TraceBank S π)(cl:CycleClosed (cylinder S) (cylProjection π))
    (A:Rows 2 (n+1)){j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker)
    (v:Rate (n+1))(f:Vec ((n+1)+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    Tendsto (fun ε=>fourHessian (cylinder S) (cylProjection π) (C.displacedField A v ε) timeAbs f)
      (𝓝[>]0) (𝓝 0):=by
  have z:=(C.real_time_vanish m ih pr up cone no B A jf jp v f fs.continuous fc).const_mul (1/2:ℂ)
  rw [mul_zero] at z
  apply z.congr';filter_upwards [self_mem_nhdsWithin] with ε ep
  exact (four_exact_slice pr up π cl (ordinary_biclosed C m ih simple _ _ _ ((nrKernel_smooth ε).of_le (by simp)) _ (fullKernel_compact _ ep) (fullKernel_smooth ..) _) f fs fc).symm
end EAC.ResultI.StrictCone.Newton16
end
