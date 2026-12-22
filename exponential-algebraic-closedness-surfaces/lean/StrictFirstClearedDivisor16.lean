module
public import StrictFirstSliceCluster16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real MeromorphicOn
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab Block16
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime]
def cleared (B:Rows k n)(P:LaurentRing (Jfield V) k)(t:ℂ)(x:Vec n):ℂ:=
  ∑r∈P.coeff.support,(clockRead _ (Qread w (P.coeff r)).num t x*
    ∏q∈P.coeff.support.erase r,clockRead _ (Qread w (P.coeff q)).den t x)*Complex.exp (lin (rowBlock B r) x)
def clearedLine (c:ℂ)(z:Vec 3)(B:Rows k n)(P:LaurentRing (Jfield V) k)(s:ℂ):ℂ:=cleared w B P (z 0) (jointPhysical w (line c z s))
theorem unit_clear (c:ℂ)(z:Vec 3)(B:Rows k n)(P:LaurentRing (Jfield V) k)(s:ℂ)
    (nz:∀r∈P.coeff.support,atom w c z (Qread w (P.coeff r)).den s≠0):
    clearedLine w c z B P s=(∏r∈P.coeff.support,atom w c z (Qread w (P.coeff r)).den s)*physicalValue w c z B P s:=by
  classical
  let a:=fun r=>atom w c z (Qread w (P.coeff r)).den s
  let b:=fun r=>atom w c z (Qread w (P.coeff r)).num s
  change (∑r∈P.coeff.support,(b r*∏q∈P.coeff.support.erase r,a q)*Complex.exp (phase w c z B r s))=
    (∏q∈P.coeff.support,a q)*(∑r∈P.coeff.support,b r/a r*Complex.exp (phase w c z B r s))
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r hr
  rw [←Finset.mul_prod_erase _ _ hr];field_simp [show a r≠0 from nz r hr]
theorem clear_disc (c:ℂ)(z:Vec 3)(B:Rows k n)(P:LaurentRing (Jfield V) k){R ρ:ℝ}(inside:R<ρ)
    (ha:∀s∈ball (0:ℂ) ρ,∀p,AnalyticAt ℂ (atom w c z p) s)
    (hp:∀s∈ball (0:ℂ) ρ,∀r,AnalyticAt ℂ (phase w c z B r) s)
    (nz:∀s∈ball (0:ℂ) ρ,∀r∈P.coeff.support,atom w c z (Qread w (P.coeff r)).den s≠0):
    divisor (clearedLine w c z B P) (closedBall 0 R)=divisor (physicalValue w c z B P) (closedBall 0 R):=by
  let u(s):=∏r∈P.coeff.support,atom w c z (Qread w (P.coeff r)).den s
  have au:AnalyticOnNhd ℂ u (ball (0:ℂ) ρ):=by
    intro s hs;apply Finset.analyticAt_fun_prod;intro r _;exact ha s hs _
  have un(s)(hs:s∈ball (0:ℂ) ρ):u s≠0:=Finset.prod_ne_zero_iff.mpr (nz s hs)
  have af:AnalyticOnNhd ℂ (physicalValue w c z B P) (ball 0 ρ):=by
    intro s hs;apply Finset.analyticAt_fun_sum;intro r hr;exact ((ha s hs _).div (ha s hs _) (nz s hs r hr)).mul (hp s hs r).cexp
  have eq(s)(hs:s∈ball (0:ℂ) ρ):clearedLine w c z B P=ᶠ[𝓝 s] u*physicalValue w c z B P:=by
    filter_upwards [isOpen_ball.mem_nhds hs] with a ha;exact unit_clear w c z B P a (nz a ha)
  have ac:AnalyticOnNhd ℂ (clearedLine w c z B P) (ball (0:ℂ) ρ):=fun s hs=>((au s hs).mul (af s hs)).congr (eq s hs).symm
  ext x;by_cases h:x∈closedBall (0:ℂ) R
  · have hx:=closedBall_subset_ball inside h
    rw [(ac.mono (closedBall_subset_ball inside)).divisor_apply h,(af.mono (closedBall_subset_ball inside)).divisor_apply h,
      analyticOrderAt_congr (eq x hx),analyticOrderAt_mul (au x hx) (af x hx),(au x hx).analyticOrderAt_eq_zero.mpr (un x hx),zero_add]
  · exact ((divisor _ _).apply_eq_zero_of_notMem h).trans ((divisor _ _).apply_eq_zero_of_notMem h).symm
end EAC.ResultI.Weighted15.Leaf16.First
end

