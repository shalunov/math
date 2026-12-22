module
public import StrictCylinderTraceSlice16
public import StrictFourAbsLimit16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan
variable {n:ℕ}
def ixPair {v:ℕ}(k a:Fin v):Fin 2→Fin v:=Fin.cons k (fun _=>a)
theorem ixPair_rows {v:ℕ}(k a:Fin v):
    (X ∘ ixPair k a : Fin 2→Normal14.BP v)=Fin.cons (X k) (fun _=>X a):=by
  funext i;fin_cases i <;>rfl
def roomFour (S:Set (Vec n))(π:Vec n→Vec 2)(F:FourField (n+1))(f:Vec (n+1)→ℂ)(t:ℂ):ℂ:=
  ∑b,∑l,∑a,∑k,roomTrace S π (ixPair k a) (ixPair l b) (fun y=>f y*F k a l b y) t
theorem four_time_slice {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)(π:Vec n→Vec 2)
    {F:FourField (n+1)}(sm:∀i j k l,Smooth (F i j k l))
    (f:Vec (n+1)→ℂ)(fc:Continuous f)(hs:HasCompactSupport f):
    Tendsto (fun m=>fourTime (cylinder S) (cylProjection π) F (fun y=>(thinKernel absKernel (width m) (timeIm y):ℂ)*f y))
      atTop (𝓝 (∫t:ℝ,roomFour S π F f (t:ℂ))):=by
  let H:=fun b l a k (y:Vec (n+1))=>f y*F k a l b y
  let T:=fun b l a k=>roomTrace S π (ixPair k a) (ixPair l b) (H b l a k)
  have cont b l a k:Continuous (T b l a k):=slice_continuous S pr up π _ _ _ (fc.mul (sm ..).continuous) hs.mul_right
  have comp b l a k:HasCompactSupport (T b l a k):=roomTrace_compact S π _ _ _ hs.mul_right
  have int b l a k:Integrable (fun t:ℝ=>T b l a k (t:ℂ)) volume:=
    ((cont ..).comp Complex.continuous_ofReal).integrable_of_hasCompactSupport
       ((comp ..).comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding)
  have eq:(∫t:ℝ,roomFour S π F f (t:ℂ))=∑b,∑l,∑a,∑k,∫t:ℝ,T b l a k (t:ℂ):=by
    change (∫t:ℝ,∑b,∑l,∑a,∑k,T b l a k (t:ℂ))=_
    simp_rw [integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>int ..)))),
      integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>int ..))),
      integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>int ..)),integral_finsetSum _ (fun _ _=>int ..)]
  rw [eq];apply tendsto_finsetSum _;intro b _;apply tendsto_finsetSum _;intro l _
  apply tendsto_finsetSum _;intro a _;apply tendsto_finsetSum _;intro k _
  have lim:=room_trace_slice pr up π (ixPair k a) (ixPair l b) (H b l a k) (fc.mul (sm ..).continuous) hs.mul_right
  simp only [ixPair_rows] at lim
  exact lim.congr (fun m=>by apply congrArg (cycleCoeff _ _ _ _);funext y;dsimp only [H];ring)
/-- Ordinary balanced fan or arbitrary closed (2,2) field, without an assumed
potential factorization: the actual absolute-time Hessian is the real slice. -/
theorem four_exact_slice {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)(π:Vec n→Vec 2)
    (cl:CycleClosed (cylinder S) (cylProjection π)){F:FourField (n+1)}(bc:BiClosed F)
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    fourHessian (cylinder S) (cylProjection π) F timeAbs f=(1/2:ℂ)*(∫t:ℝ,roomFour S π F f (t:ℂ)):=by
  have h:=four_abs_limit (cylinder_prime pr) (cylinder_dim_upper up) (cylProjection π) bc.1 f fs fc
  have rhs:=(four_time_slice pr up π bc.1 f fs.continuous fc).const_mul (1/2:ℂ)
  exact tendsto_nhds_unique h (rhs.congr (fun m=>(four_abs_identity (cylinder_prime pr) (cylinder_dim_upper up) cl bc f fs fc (width_pos m)).symm))
end EAC.ResultI.StrictCone.Newton16
end
