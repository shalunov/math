module
public import StrictClearedResidual16
public import StrictPrintedMark16
public import StrictOriginalPriorRegion16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Topology Algebra Polynomial Metric Real MeromorphicOn
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
structure ResidualPresentation (A:Rows k n)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (T B.L) b) where
  coeff:Row b→Presentation n k
  read:∀a:Row b,∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A η x→
    (residueCoeff B P a).eval₂ η.toRingHom t=ambientRead A (coeff a) t x
def residualPresentation (A:Rows k n)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (T B.L) b):
    ResidualPresentation A B P where
  coeff a:=(old_mark_rep A (residueCoeff B P a)).choose
  read a:=(old_mark_rep A (residueCoeff B P a)).choose_spec
variable {A:Rows k n}{B:DifferentialLeaf (OldRing q A)}{P:LaurentRing (T B.L) b}
def ResidualPresentation.atPoint (D:ResidualPresentation A B P)(C:Rows b n)(t:ℂ)(x:Vec n):ℂ:=
  ∑a∈P.coeff.support,ambientRead A (D.coeff a) t x * Complex.exp (lin a (addMap C x))
theorem ResidualPresentation.actual (D:ResidualPresentation A B P)(C:Rows b n)(t:ℂ)(u:Vec n)
    (p:OldArc (addRead q A) (mulRead q A))(s:ℂ)(pt:p.clock=t)(fit:Fits A (p.η s) u)
    (live:∀a∈P.coeff.support,p.poly (displayTime B (P.coeff a)).den s≠0):
    D.atPoint C t u=p.poly (residueDen B P) s * valF B (fun i=>rowSlot q A (C i)) P p s:=by
  rw [read_cleared B _ P p s live]
  apply Finset.sum_congr rfl;intro a ha
  have mark:=D.read a (p.η s) u t fit
  have eq:p.poly (residueCoeff B P a) s=ambientRead A (D.coeff a) t u:=by simpa only [OldArc.poly,pt] using mark
  rw [eq];congr 2
  simp only [weightArg,map_sum,map_zsmul,lin,addMap]
  apply Finset.sum_congr rfl;intro i _;rw [zsmul_eq_mul]
  have e:=fit (.inr (.inl (C i)));exact congrArg (fun z:ℂ=>(a i:ℂ)*z) e.symm
theorem ResidualPresentation.holomorphic (D:ResidualPresentation A B P)(w:WeightedContact V)(C:Rows b n)
    {t:ℂ}{z:Vec 2}(tn:t≠0)(hol:AnalyticAt ℂ w.s (t,z)):
    AnalyticAt ℂ (fun u=>D.atPoint C t (restored w t u)) z:=by
  apply Finset.analyticAt_fun_sum;intro a _
  apply AnalyticAt.fun_mul (mark_analytic w tn hol A (D.coeff a));apply AnalyticAt.cexp
  apply lin_analytic;intro i;apply lin_analytic;intro j;exact (analyticAt_pi_iff.mp (read_analytic w tn hol)) j
end EAC.ResultI.Weighted15.Block16
end
