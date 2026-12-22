module
public import ECCountKeptSet16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1550000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}{req:Point n→Prop}
theorem retained_positive_serves (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
    (Q:LaurentOver (baseRing q A) b)(guard:GuardedPair V req w.U w.P w.Q)
    (readF:∀p:Point n,Torus p.2→blockRead w.P (pairMap w.U p)=physicalCut (noneRows n) A L.eqn p)
    (readG:∀p:Point n,Torus p.2→blockRead w.Q (pairMap w.U p)=physicalCut A C Q p):
    ∃r:ℝ,0<r∧∀s:ℝ,0<s→s≤r→
    (∀p:MvPolynomial (Coord n) ℂ,(∃z∈V,MvPolynomial.eval (coords z) p≠0)→exclusionSmall w v A C L.eqn Q s p)→
    keptPositive w v A C L.eqn Q s→Served V req:=by
  obtain ⟨r,rp,sheet⟩:=original_sheet_box sf w wb v vi
  obtain ⟨u,up,c,_,proper⟩:=physical_prior_mask hq sf w wb v vi A ord L ker
  obtain ⟨h,pol,live,hit⟩:=guard
  obtain ⟨p,read⟩:=as_polynomial pol
  have lp:∃z∈V,MvPolynomial.eval (coords z) p≠0:=by
    obtain ⟨z,m,n⟩:=live;exact ⟨z,m,(read _).symm ▸ n⟩
  refine ⟨min r u,lt_min rp up,?_⟩;intro s sp sm exclude positive
  obtain ⟨b,bp,kept⟩:=positive
  obtain ⟨m,δ,dp,small⟩:=exclude p lp (b/2) (by positivity)
  obtain ⟨p₀,nz,imp⟩:=proper m
  obtain ⟨γ,front⟩:=kept p₀ nz
  let tc:=chartClock
  have tend:Tendsto chartClock atTop (𝓝 (0:ℂ)):=(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1
  have late:=((small (γ+c)).and (tend.eventually (ball_mem_nhds _ (lt_min rp up)))).and
    ((chartClock_tendsto.eventually self_mem_nhdsWithin).and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨Y,body,⟨upper,time⟩,nt,yp⟩:=(front.and_eventually late).exists
  by_contra fail
  have rel:fullRegionMass (printedPlane w (noneRows n) A L.eqn (tc Y)) (printedPlane w A C Q (tc Y))
    (keptZone w v A p₀ s γ Y)≤fullRegionMass (printedPlane w (noneRows n) A L.eqn (tc Y)) (printedPlane w A C Q (tc Y)) (badSet w A C L.eqn Q p m (imagCenter v) s (γ+c) δ (tc Y)):=by
    apply restrict_region;intro x old fz gz
    have xy:=old.1
    let x₀:=restored w (tc Y) (pairVec x)
    have base:x₀∈addClosure V:=(sheet _ (ball_subset_ball (min_le_left ..) time) nt _
      (ball_subset_ball (sm.trans (min_le_left ..)) xy)).1
    have sc:EACJensen16.OldGrowth.scale w.a (tc Y,pairVec x)=Y^w.a:=by simp [tc,EACJensen16.OldGrowth.scale,chartClock_spec yp]
    have z:fixedMark w A (rawSlow A L.eqn) (tc Y) (pairVec x)=0:=by
      simpa only [slow_plane_eq,Function.comp_apply] using fz
    have old':=imp _ (ball_subset_ball (min_le_right ..) time) nt _ (ball_subset_ball (sm.trans (min_le_right ..)) xy)
      z γ (by rw [sc];exact old.2)
    have hzero:h (coords (graph x₀))=0:=by
      by_contra otherwise
      exact fail ⟨x₀,hit x₀ base ((readF _ (expo_torus x₀)).trans fz) ((readG _ (expo_torus x₀)).trans gz) otherwise⟩
    refine ⟨xy,fz,gz,old',?_⟩
    change ‖MvPolynomial.eval (coords (graph x₀)) p‖≤_
    rw [←read _,hzero,norm_zero];exact (exp_pos _).le
  have mulp:0<Y^w.a*Y^w.b:=by positivity
  have gap:ENNReal.ofReal ((b/2)*(Y^w.a*Y^w.b))<ENNReal.ofReal (b*(Y^w.a*Y^w.b)):=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos bp mulp)).mpr (mul_lt_mul_of_pos_right (by linarith) mulp)
  exact (not_le_of_gt gap) (body.trans (rel.trans upper))
end EAC.ResultI.Weighted15.Divisor16
end
