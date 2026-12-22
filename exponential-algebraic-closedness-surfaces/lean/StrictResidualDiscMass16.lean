module
public import StrictPhysicalResidualTest16
public import StrictActualMarkedDisc16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Algebra Polynomial Metric Real MeromorphicOn
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth 
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
variable {w:WeightedContact V}{A:Rows k n}{t:ℂ}{x:Vec 2}{j:Fin 2}{T:ℝ}{g:Vec 2→ℂ}
theorem ResidualPresentation.graph_divisor {B:DifferentialLeaf (OldRing q A)}{P:LaurentRing (Clock.T B.L) b}
    (L:ResidualPresentation A B P)(D:GraphDisc w A q t x j T g)(C:Rows b n){r d:ℝ}
    (hd:d<r)(small:r≤1/(16*T^3))
    (live:∀s∈ball (0:ℂ) r,∀a∈P.coeff.support,D.p.poly (displayTime B (P.coeff a)).den s≠0):
    divisor (fun s=>L.atPoint C t (restored w t (D.h s))) (closedBall 0 d)=
    divisor (valF B (fun i=>rowSlot q A (C i)) P D.p) (closedBall 0 d):=by
  let Q:=fun s=>L.atPoint C t (restored w t (D.h s))
  let f:=valF B (fun i=>rowSlot q A (C i)) P D.p
  let u:=D.p.poly (residueDen B P)
  have localEq:EqOn Q (u*f) (ball (0:ℂ) r):=by
    intro s hs
    exact L.actual C t _ D.p s D.clock (D.onDisc s (ball_subset_ball small hs)).2.2.2.2.2.2.1 (live s hs)
  have pol(s:ℂ)(hs:s∈ball (0:ℂ) r)(a:Polynomial (OldRing q A)):AnalyticAt ℂ (D.p.poly a) s:=by
    obtain all:= (D.onDisc s (ball_subset_ball small hs)).2.2.2.2.2.2.2
    induction a using Polynomial.induction_on' with
    | add a b ha hb=>rw [show D.p.poly (a+b)=D.p.poly a+D.p.poly b by funext z;exact Polynomial.eval₂_add _ _];exact ha.add hb
    | monomial m c=>rw [show D.p.poly (monomial m c)=(fun z=>D.p.η z c*D.p.clock^m) by funext z;exact Polynomial.eval₂_monomial ..];exact (all c).mul analyticAt_const
  have fu:AnalyticOnNhd ℂ u (ball (0:ℂ) r):=fun s hs=>pol s hs _
  have ff:AnalyticOnNhd ℂ f (ball (0:ℂ) r):=fun s hs=>valF_hol B _ P D.p (D.onDisc s (ball_subset_ball small hs)).2.2.2.2.2.2.2 (live s hs)
  have unit(s:ℂ)(hs:s∈ball (0:ℂ) r):u s≠0:=by
    let φ:=Polynomial.eval₂RingHom (D.p.η s).toRingHom D.p.clock
    change φ (∏a∈P.coeff.support,(displayTime B (P.coeff a)).den)≠0
    rw [map_prod];exact Finset.prod_ne_zero_iff.mpr (live s hs)
  have eq(s:ℂ)(hs:s∈ball (0:ℂ) r):Q=ᶠ[𝓝 s]u*f:=by filter_upwards [isOpen_ball.mem_nhds hs] with y hy;exact localEq hy
  have fq:AnalyticOnNhd ℂ Q (ball (0:ℂ) r):=fun s hs=>((fu s hs).mul (ff s hs)).congr (eq s hs).symm
  change divisor Q _=divisor f _
  ext s;by_cases h:s∈closedBall (0:ℂ) d
  · have hs:=closedBall_subset_ball hd h
    rw [(fq.mono (closedBall_subset_ball hd)).divisor_apply h,(ff.mono (closedBall_subset_ball hd)).divisor_apply h,
      analyticOrderAt_congr (eq s hs),analyticOrderAt_mul (fu s hs) (ff s hs),(fu s hs).analyticOrderAt_eq_zero.mpr (unit s hs),zero_add]
  · exact ((divisor Q _).apply_eq_zero_of_notMem h).trans ((divisor f _).apply_eq_zero_of_notMem h).symm
end EAC.ResultI.Weighted15.Block16
end
