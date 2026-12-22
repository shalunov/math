module
public import WeightedOriginalPriorShadow16
public import WeightedFirstSparsePrice16
public import StrictFirstOriginalCurrent16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem old_shadow (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (A:Rows k n)(ord:RowBudget w A w.a):
    ∃r>0,∀(R:ℝ)(rp:0<R),R≤r→∀c:ℂ,∀F:LaurentOver (baseRing q (noneRows n)) k,∀ne:F.coeff.support.Nonempty,
      FirstReal w v A R c F.coeff.support ne (printedPlane w (noneRows n) A F)→∀h:Ring w,h≠0→∀u>0,∃m:ℕ,∀ᶠY:ℝ in atTop,
        let t:=chartClock Y;let χ:=enclosingTest v (R/3) (div_pos rp (by norm_num))
        (∫⁻z,fullTestedMass (equation (shear c) z) (printedPlane w (noneRows n) A F t)
          (fun p=>if ‖atom w c (vecClock (t,p)) h 0‖≤exp (-(m:ℝ)*depth t) then ENNReal.ofReal (χ p) else 0))≤ENNReal.ofReal (u*Y^w.a):=by
  letI:(Return14.coordIdeal (addClosure V)).IsPrime:=Return14.coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨O,oo,oc,prior⟩:=actual_floor sf w wb v vi
  obtain ⟨r₁,p₁,sub⟩:=Metric.mem_nhds_iff.mp (oo.mem_nhds oc)
  obtain ⟨r₂,p₂,analytic⟩:=shared_analytic sf w wb v vi
  obtain ⟨r₃,p₃,he⟩:=track_height w v vi A ord
  refine ⟨min (r₁/7) (min r₂ r₃),lt_min (by positivity) (lt_min p₂ p₃),?_⟩
  intro R rp ls c F ne read h hn u up
  let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) (4*R)
  have tu:T⊆U:=closedBall_subset_ball (by linarith)
  have inc:U⊆O:=(ball_subset_ball (by have :=ls.trans (min_le_left ..);linarith :6*R≤r₁)).trans sub
  obtain ⟨g,ag,az,floor⟩:=prior h hn
  let D:=fun Y:ℝ=>Y^w.a
  let H:=fun Y:ℝ=>fun p=>unscaledHeight w A F.coeff.support ne (chartClock Y) p/D Y
  let G:=fun Y:ℝ=>printedPlane w (noneRows n) A F (chartClock Y)
  let P:=fun Y:ℝ=>fun p:Plane=>atom w c (vecClock (chartClock Y,p)) h 0
  let χ:=enclosingTest v (R/3) (by positivity)
  let ψ:=enclosingTest v R rp
  have xs:tsupport (χ:Plane→ℝ)⊆closedBall (planeCenter v) R:=by rw [χ.tsupport_eq];apply closedBall_subset_closedBall;change 3*(R/3)≤R;linarith
  have xt:tsupport (χ:Plane→ℝ)⊆T:=xs.trans (closedBall_subset_closedBall (by linarith))
  have pt:tsupport (ψ:Plane→ℝ)⊆T:=by rw [ψ.tsupport_eq];apply closedBall_subset_closedBall;change 3*R≤4*R;linarith
  obtain ⟨B,coord⟩:=coord_pencils (shear c) (U:=U) measurableSet_ball
  obtain ⟨b,bp,hh⟩:=he R rp ((le_min_iff.mp ls).2.trans (min_le_right ..)) _ ne
  have hol:=chartClock_tendsto.eventually (analytic R rp ((le_min_iff.mp ls).2.trans (min_le_left ..))).2
  obtain ⟨Z,zr⟩:=(first_formats w A F ord).2.1
  obtain ⟨m,est⟩:=remove_prior (shear c) isOpen_ball (isCompact_closedBall (planeCenter v) (4*R)) B
    (χ:=χ) χ.contDiff χ.hasCompactSupport (fun _=>χ.nonneg) (ψ:=ψ) ψ.contDiff ψ.hasCompactSupport (fun _=>ψ.nonneg)
    (fun p hp=>ψ.one_of_mem_closedBall ((closedBall_subset_closedBall (by change R≤2*R;linarith)) (xs hp)))
    (xt.trans tu) xt (pt.trans tu) pt G D (fun Y=>depth (chartClock Y)) H P g ag az
    (fun K ki kc no=>by obtain ⟨m,ev⟩:=floor c K (ki.trans inc) kc no;exact ⟨m,chartClock_tendsto.eventually ev⟩) bp.le
    (by
      filter_upwards [hol,chartClock_tendsto.eventually hh,eventually_gt_atTop (0:ℝ)] with Y hol bound yp
      have dp:0<D Y:=pow_pos yp _
      refine ⟨dp,fun p pm=>?_,fun p pm=>?_⟩
      · rw [show G Y=flatRead (jointPhysical w) (bothRows A) Z (chartClock Y) from (zr _).symm]
        exact flat_hol w _ _ _ _ (hol.1 p pm)
      · dsimp only [H];rw [abs_div,abs_of_pos dp,div_le_iff₀ dp];simpa only [D,chartScale w.a yp] using bound p pm.2)
    (fun f sc hc nn fs y yp=>read B coord f sc hc nn (fs.trans xs) y yp) (u*(2*Real.pi)) (by positivity)
  refine ⟨m,?_⟩;filter_upwards [est,eventually_gt_atTop (0:ℝ)] with Y bound yp
  exact (unscale_mass (pow_pos yp _) (by positivity) bound).trans_eq (by congr 1;field_simp [Real.pi_ne_zero])
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
