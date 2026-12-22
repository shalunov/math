module
public import StrictFirstRealClearing16
public import StrictFirstPencilPack16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.First Return14 Normal14 StrictCone StrictCone.Freeze15 Wronskian16 Divisor16 Phase15
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime]
def residualPlane (B:Rows k n)(P:LaurentRing (Jfield V) k)(t:ℂ)(q:Plane):ℂ:=cleared w B P t (jointPhysical w (vecClock (t,q)))
theorem pencil_move (c u x t s:ℂ):First.line c (vecClock (t,pencilLift c u x)) s=vecClock (t,pencilPoint c u x s):=by
  ext i;fin_cases i
  · rfl
  · change u-c*x-c*s=u-c*(x+s);ring
  · rfl
theorem centered_read (c u x t:ℂ)(B:Rows k n)(P:LaurentRing (Jfield V) k):
    clearedLine w c (vecClock (t,pencilLift c u x)) B P=residualPlane w B P t∘pencilPoint c u x:=by
  funext s;unfold clearedLine residualPlane Function.comp;rw [pencil_move];rfl
theorem cleared_hol (c:ℂ)(z:Vec 3)(s:ℂ)(B:Rows k n)(P:LaurentRing (Jfield V) k)(nz:z 0≠0)
    (hol:AnalyticAt ℂ w.s (unpack (First.line c z s))):AnalyticAt ℂ (clearedLine w c z B P) s:=by
  let a(i:Row k):=atom w c z (Qread w (P.coeff i)).num
  let b(i:Row k):=atom w c z (Qread w (P.coeff i)).den
  change AnalyticAt ℂ (fun t=>∑r∈P.coeff.support,(a r t*(∏q∈P.coeff.support.erase r,b q t))*Complex.exp (phase w c z B r t)) s
  apply Finset.analyticAt_fun_sum;intro r hr
  apply AnalyticAt.mul _ (phase_analytic w c z s nz hol B r).cexp
  apply (atom_analytic w c z s nz hol _).mul
  apply Finset.analyticAt_fun_prod;intro i _;exact atom_analytic w c z s nz hol _
end EAC.ResultI.Weighted15.Block16
end

