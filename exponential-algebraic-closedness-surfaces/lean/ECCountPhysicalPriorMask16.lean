module
public import ECCountFirstExplicitMask16
public import ECCountDepthBudget16
public import StrictUniformMarkRadius16
public import StrictOriginalSheetNeighborhood16
public import StrictPrintedGuardCollar16
public import StrictPrintedOldPlaces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem prior_mask_on_curve (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (ker:∀G,relativeEval hq hc (noneRows n) A G=0↔F∣G)(m:PriorMark q A):
    ∃p:Presentation n k,p.map (aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0 ∧
      ∀(x:Vec n),x∈addClosure V→L.vanishes (graph x)→∀t:ℂ,
      ambientRead A p t x=ambientRead A m.form t x*ambientRead A (priorGuard A L.guard) t x:=by
  obtain ⟨M,rep,_,_,read⟩:=old_mark_first_stage hq hc A L ker m.cut m.live
  let u:=priorGuard A L.guard
  have hu:u.map (aeval (R:=ℂ) (oldSlot q A)).toRingHom=guardPoly A L.guard:=by simp [u,priorGuard,guardPoly]
  refine ⟨M*u,?_,?_⟩
  · rw [Polynomial.map_mul,rep,hu];exact mul_ne_zero m.live (guardPoly_nonzero hq hc A _ L.guard_ne)
  intro x hx root t
  have fac:ambientRead A (M*u) t x=ambientRead A M t x*ambientRead A u t x:=Polynomial.eval₂_mul _ _
  rw [fac];change _=_*ambientRead A u t x
  by_cases hu:ambientRead A u t x=0
  · rw [hu,mul_zero,mul_zero]
  have live:L.live (graph x):=fun z=>hu ((priorGuard_read A L.guard t x).trans z)
  obtain ⟨η,fit⟩:=printed_old_place hq hc A L (graph x) (expo_torus x) hx live root
  rw [←read η x fit t,←m.read η x t fit]
theorem physical_prior_mask (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    ∃r>0,∃c≥0,∀m:PriorMark q A,∃p:Presentation n k,p.map (aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0 ∧
      ∀t∈ball (0:ℂ) r,t≠0→∀x∈ball (imagCenter v) r,fixedMark w A (rawSlow A L.eqn) t x=0→
      ∀γ:ℝ,exp (-(γ*scale w.a (t,x)))≤‖fixedMark w A p t x‖→
       exp (-((γ+c)*scale w.a (t,x)))≤‖fixedMark w A m.form t x‖:=by
  obtain ⟨r,rp,sheet⟩:=original_sheet_box sf w wb v vi
  obtain ⟨c,cp,s,sp,B⟩:=ambient_neighborhood w _ vi A ord (priorGuard A L.guard)
  refine ⟨min r s,lt_min rp sp,c,cp,?_⟩
  intro m
  obtain ⟨p,nz,eq⟩:=prior_mask_on_curve hq sf.1.1 A L ker m
  refine ⟨p,nz,?_⟩;intro t ht tn x hx root γ hγ
  have ins:= (sheet t (ball_subset_ball (min_le_left ..) ht) tn x (ball_subset_ball (min_le_left ..) hx)).1
  have pv:L.vanishes (graph (restored w t x)):= (rawSlow_read A L.eqn (restored w t x) t).symm.trans root
  have fac:=congrArg norm (eq _ ins pv t)
  change ‖fixedMark w A p t x‖=_ at fac
  rw [norm_mul] at fac
  have upper:‖fixedMark w A (priorGuard A L.guard) t x‖≤exp (c*scale w.a (t,x)):=
    (B t (ball_subset_ball (min_le_right ..) ht) tn x (ball_subset_ball (min_le_right ..) hx)).2.1
  exact depth_lower (hγ.trans (fac.le.trans (mul_le_mul_of_nonneg_left upper (norm_nonneg _))))
end EAC.ResultI.Weighted15.Block16
end
