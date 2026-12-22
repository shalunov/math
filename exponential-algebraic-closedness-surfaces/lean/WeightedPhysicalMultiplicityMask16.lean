module
public import WeightedActualFirstControl16
public import ECCountProperMinorCut16
public import ECCountPhysicalPriorMask16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem derivative_under_pair {g:Vec 2→ℂ}{p:Plane}(a:AnalyticAt ℂ g (pairVec p))
    (z:fderiv ℂ (g∘pairVec) p=0):fderiv ℂ g (pairVec p)=0:=by
  have b:AnalyticAt ℂ toPhys (pairVec p):=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 0).analyticAt _).prod ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 1).analyticAt _)
  have eq:(g∘pairVec)∘toPhys=g:=by funext u;simp only [comp_apply,of_toPhys]
  have d: DifferentiableAt ℂ (g∘pairVec) (toPhys (pairVec p)):= by simpa only [to_ofPhys] using (a.comp (pairVec_analytic p)).differentiableAt
  rw [←congrArg (fun G=>fderiv ℂ G (pairVec p)) eq,fderiv_comp _ d b.differentiableAt,to_ofPhys,z];rfl
theorem physical_simple (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (A:Rows k n)(ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pr:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:RowBudget w A w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃M:Presentation n k,properDepth (q:=q) A M∧∃r>0,∀ᶠY:ℝ in atTop,
      let f:=vectorRead (fixedMark w A (rawSlow A L.eqn)) Y
      ∀p∈ball (planeCenter v) r,f p=0→fderiv ℂ f p=0→vectorRead (fixedMark w A M) Y p=0:=by
  obtain ⟨j,cut,cn,P,rep,c,cp,r,rp,probe⟩:=actual_minor_cut hq sf st w wb A ai sat kp kn lo hi L pr ker ord v vi
  let m:PriorMark q A:=⟨cut,cn,P,rep⟩
  obtain ⟨M,mp,reads⟩:=prior_mask_on_curve hq sf.1.1 A L ker m
  obtain ⟨s,sp,original⟩:=original_sheet_box sf w wb v vi
  obtain ⟨o,op,near⟩:=source_collar w v vi
  let R:=min r (min s o);have pR:0<R:=lt_min rp (lt_min sp op)
  refine ⟨M,mp,R,pR,?_⟩
  filter_upwards [near,(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds (0:ℂ) pR),eventually_gt_atTop (1:ℝ)] with Y loc tm yl
  let t:=chartClock Y;have tn:t≠0:=loc.1
  have ts:‖t‖≤1:=by rw [show ‖t‖=Y⁻¹ from chartClock_spec (zero_lt_one.trans yl)];exact inv_le_one_of_one_le₀ yl.le
  intro f p pm root dv
  let x:=pairVec p
  have xi:x∈ball (imagCenter v) R:=(pairVec_center v ▸ pairVec_dist p (planeCenter v)).trans_lt pm
  have inr:R≤r:=min_le_left ..;have ins:R≤s:=(min_le_right ..).trans (min_le_left ..);have ino:R≤o:=(min_le_right ..).trans (min_le_right ..)
  have orig:restored w t x∈addClosure V:=(original t (ball_subset_ball ins tm) tn x (ball_subset_ball ins xi)).1
  have wipe:L.vanishes (EAC.graph (restored w t x)):= (rawSlow_read A L.eqn (restored w t x) t).symm.trans root
  have ap:=loc.2 p (ball_subset_ball ino pm)
  have dz:=derivative_under_pair (mark_analytic w tn ap A (rawSlow A L.eqn)) dv
  have eq:=reads _ orig wipe t
  change fixedMark w A M t x=fixedMark w A P t x*fixedMark w A (priorGuard A L.guard) t x at eq
  change fixedMark w A M t x=0;rw [eq]
  by_cases empty:fixedMark w A (priorGuard A L.guard) t x=0
  · rw [empty,mul_zero]
  · have test:=probe t (ball_subset_ball inr tm) tn ts x (ball_subset_ball inr xi) root empty
    change fderiv ℂ (fixedMark w A (rawSlow A L.eqn) t) x=0 at dz
    rw [dz,ContinuousLinearMap.zero_apply,norm_zero,mul_zero] at test
    exact mul_eq_zero_of_left (norm_le_zero_iff.mp test) _
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
