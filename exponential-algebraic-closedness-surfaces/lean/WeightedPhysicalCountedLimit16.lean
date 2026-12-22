module
public import WeightedFirstScalarLimit16
public import WeightedReducedMaskRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
def limitAct (H:Plane→ℝ)(c:ℂ)(χ:Plane→ℝ):ℝ:=(∫p,H p*curveLevi χ p (-c,1))/(2*Real.pi)
theorem printed_measure (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(e:Fin k↪Fin n)(wt:∀i,scaleWeights w (e i)=w.a)
    (A:Rows k n)(eqA:selectRows e*w.U=A)(ai:Indep A)(ord:RowBudget w A w.a)
    (F:LaurentOver (baseRing q (noneRows n)) k)(ne:F.coeff.support.Nonempty):
    let f:=vectorRead (fixedMark w A (rawSlow A F))
    let H:=fun p:Plane=>newtonMax F.coeff.support ne (selectedSignal w e 0 (pairVec p))
    ∃r>0,∃bad:Set ℂ,bad.Countable ∧∀c∉bad,∀R>0,R≤r→∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→
      (∀p,0≤χ p)→tsupport χ⊆closedBall (planeCenter v) R→
      (∀ᶠY:ℝ in atTop,countedTest c (f Y) χ≠⊤)∧
      Tendsto (fun Y=>(countedTest c (f Y) χ).toReal/Y^w.a) atTop (𝓝 (limitAct H c χ)):=by
  intro f H
  obtain ⟨r₀,p₀,bad,ct,read⟩:=original_first_current hq sf w wb v vi code A ai ord
  obtain ⟨r₁,p₁,sheet⟩:=source_collar w v vi
  obtain ⟨r₂,p₂,active⟩:=physical_slow_active hq sf w wb v vi A ai
  obtain ⟨r₃,p₃,base⟩:=Metric.mem_nhds_iff.mp (w.openO.mem_nhds vi)
  obtain ⟨r₄,p₄,he⟩:=track_height w v vi A ord
  refine ⟨min (min r₀ r₄) (min r₁ (min r₂ r₃)/7),by positivity,bad,ct,?_⟩
  intro c good R rp hr χ sc hc nn hs
  let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) R
  have tu:T⊆U:=closedBall_subset_ball (by linarith)
  have big:6*R≤min r₁ (min r₂ r₃):=by have:=hr.trans (min_le_right ..);linarith
  have loc(p)(m:p∈U):p∈ball (planeCenter v) r₁∧p∈ball (planeCenter v) r₂∧pairVec p∈w.O:=by
    refine ⟨ball_subset_ball (big.trans (min_le_left ..)) m,ball_subset_ball (big.trans ((min_le_right ..).trans (min_le_left ..))) m,base ?_⟩
    exact (pairVec_center v ▸ pairVec_dist p (planeCenter v)).trans_lt ((ball_subset_ball (big.trans ((min_le_right ..).trans (min_le_right ..)))) m)
  let h:=fun (Y:ℝ)(p:Plane)=>unscaledHeight w A F.coeff.support ne (chartClock Y) p/Y^w.a
  obtain ⟨B,coord⟩:=coord_pencils (shear c) (U:=U) measurableSet_ball
  have fit:FirstReal w v A R c F.coeff.support ne (printedPlane w (noneRows n) A F):=(read R rp (hr.trans ((min_le_left ..).trans (min_le_left ..))) c good).1 F ne
  have eq(Y):printedPlane w (noneRows n) A F (chartClock Y)=f Y:=slow_plane_eq .. 
  obtain ⟨bound,bp,bd⟩:=he R rp (hr.trans ((min_le_left ..).trans (min_le_right ..))) _ ne
  have Fe:F≠0:=by intro eq;subst F;simpa using ne
  apply weighted_read_limit (F:=f) isOpen_ball (isCompact_closedBall (planeCenter v) R) tu c B _ h H sc hc nn hs bp.le
  · filter_upwards [sheet,active,chartClock_tendsto.eventually bd,eventually_gt_atTop (0:ℝ)] with Y old act bound yp
    refine ⟨pow_pos yp _,fun p pm=>(source_holomorphic (q:=q) (b:=0) w Y p old.1 (old.2 p (loc _ pm).1)).1 A (rawSlow A F),
      fun p pm=>act p (loc _ pm).2.1 F Fe,?_,?_⟩
    · intro p pm;have phys:AnalyticAt ℂ (fun x:Plane=>jointPhysical w (vecClock (chartClock Y,x))) p:=
        (read_analytic w old.1 (old.2 p (loc _ pm).1)).comp (pairVec_analytic p)
      have ca:Continuous (addMap A):=by rw [show addMap A=⇑(integralRows A).toContinuousLinearMap from funext fun z=>(integralRows_apply A z).symm];exact (integralRows A).toContinuousLinearMap.continuous
      exact (((newtonMax_cont _ ne).continuousAt.comp (ca.continuousAt.comp phys.continuousAt)).div_const _).continuousWithinAt
    · intro p pm;change |unscaledHeight _ _ _ _ _ _ / _|≤_
      rw [abs_div,abs_of_pos (pow_pos yp _),div_le_iff₀ (pow_pos yp _)];simpa only [chartScale _ yp] using bound p (closedBall_subset_closedBall (by linarith:R≤4*R) pm)
  · intro p pm
    let x:=pairVec p
    have hy:x∈w.O:=(loc _ (tu pm)).2.2
    have wh:=original_height_uniform w e w.a wt F.coeff.support ne {x} (isCompact_singleton) (singleton_subset_iff.mpr hy)
    have cv:= (wh.tendsto_at (mem_singleton x)).comp (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
    have id (t : ℂ) : jointPhysical w (vecClock (t,p)) = restored w t x := by
      rfl
    simpa only [h,H,unscaledHeight,eqA,Function.comp_def,inv_inv,chartClock,id] using cv
  · intro u up;filter_upwards [fit B coord χ sc hc nn hs u up] with Y pay
    rw [eq Y] at pay;exact pay
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
