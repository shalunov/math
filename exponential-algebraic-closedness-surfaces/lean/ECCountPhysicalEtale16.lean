module
public import ECCountEtaleSlope16
public import ECCountOldCoefficientBasis16
public import StrictOriginalSheetNeighborhood16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15
variable {n:ℕ}{S:Set (Vec n)} {V:Set (Point n)}
def repPoly (S:Set (Vec n))(u:CoordRing S):MvPolynomial (Fin n) ℂ:=(Ideal.Quotient.mk_surjective u).choose
def viewPoly (S:Set (Vec n))(u:CoordRing S)(x:Vec n):ℂ:=eval x (repPoly S u)
theorem view_at (u:CoordRing S)(x:Vec n)(hx:x∈S):viewPoly S u x=atPoint S x hx u:=by
  have rep:Ideal.Quotient.mk (coordIdeal S) (repPoly S u)=u:=(Ideal.Quotient.mk_surjective u).choose_spec
  conv_rhs=>rw [←rep]
  change eval x _=aeval x _;rw [aeval_eq_eval]
theorem view_analytic (u:CoordRing S)(x:Vec n):AnalyticAt ℂ (viewPoly S u) x:=polynomial_analytic _ _
theorem curve_view_slope {d:ℕ}(z:Fin d→CoordRing S)(a:CoordRing S)(D:ImplicitSlot z a)
    (x:ℂ→Vec n)(y:ℂ)(near:∀ᶠs in 𝓝 y,x s∈S)(an:AnalyticAt ℂ x y)(v:Fin d→ℂ)
    (dz:∀j,HasDerivAt (fun t=>viewPoly S (z j) (x t)) (v j) y)
    (live:viewPoly S (D.coeff 0) (x y)≠0):
    HasDerivAt (fun t=>viewPoly S a (x t))
     (∑j,D.slope (atPoint S (x y) near.self_of_nhds) j*v j) y:=by
  let α:Fin (d+1)→CoordRing S:=Fin.cons a z
  let c(i:Fin (d+1))(t:ℂ):ℂ:=viewPoly S (α i) (x t)
  have ac:AnalyticAt ℂ (c 0) y:=(view_analytic _ _).comp an
  let v':Fin (d+1)→ℂ:=Fin.cons (deriv (c 0) y) v
  let φ:=atPoint S (x y) near.self_of_nhds
  have rd(i):c i y=φ (α i):=view_at _ _ _
  have dj(i):HasDerivAt (c i) (v' i) y:=by
    cases i using Fin.cases with
    | zero=>exact ac.differentiableAt.hasDerivAt
    | succ j=>exact dz j
  have vanish:(fun s=>eval (fun i=>c i s) D.Q)=ᶠ[𝓝 y] fun _=>0:=by
    filter_upwards [near] with t h
    have e:=congrArg (atPoint S (x t) h) D.zero
    rw [comp_aeval_apply,aeval_eq_eval,map_zero] at e
    simpa only [c,view_at _ _ h,α] using e
  have safe:φ (D.coeff 0)≠0:=by rwa [←view_at]
  have eq:=D.slope_from_curve φ c v' y rd dj vanish safe
  exact eq ▸ (show HasDerivAt (fun t=>viewPoly S a (x t)) (v' 0) y from dj 0)
theorem plane_read_exact (w:WeightedContact V){t:ℂ}(tn:t≠0)(y:Vec 2)(hx:restored w t y∈addClosure V)
    (src:∀i,lin (rowRead w i) (w.s (t,y))=y i)(j:Fin 2):
    viewPoly _ (planeLinear w (addClosure V) j) (restored w t y)= y j / t^(axisPower w j):=by
  rw [view_at _ _ hx];apply (eq_div_iff (pow_ne_zero _ tn)).mpr
  have ev:=congrArg (pointTime (addClosure V) (restored w t y) hx t) (param_separated w (addClosure V) j)
  simp only [map_mul,map_pow,pointTime_C,pointTime_X] at ev
  rw [mul_comm,←ev,paramPoly,Fin.cons_succ,map_sum]
  simpa only [map_mul,AlgHom.commutes,seen_chart w _ t tn y hx,Algebra.algebraMap_self_apply,lin] using src j
end EAC.ResultI.Weighted15.Block16
end
