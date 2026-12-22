module
public import ECCountOriginalSecondLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem honest_test_finite {f g:Plane→ℂ}{U:Set Plane} (op:IsOpen U) (af:AnalyticOnNhd ℂ f U)
    (ag:AnalyticOnNhd ℂ g U) (nf:∀x∈U,f x=0→¬f=ᶠ[𝓝 x]0)
    {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(nn:∀x,0≤χ x)(hc:HasCompactSupport χ)(su:tsupport χ⊆U):
    fullTestedMass f g (fun x=>ENNReal.ofReal (χ x))≠⊤:=by
  obtain ⟨B⟩:=regular_bank op af
  exact (global_physical_pl op af ag nf B sc nn hc su).2.2
theorem physical_test_finite (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ai:Indep A):
    ∃r>0,∀ᶠY:ℝ in atTop,∀(F:LaurentOver (baseRing q (noneRows n)) k), F≠0→
    let f:=vectorRead (fixedMark w A (rawSlow A F)) Y
    ∀(χ:Plane→ℝ),ContDiff ℝ 2 χ→(∀x,0≤χ x)→HasCompactSupport χ→tsupport χ⊆ball (planeCenter v) r→
    (∀(C:Rows b n)(Q:LaurentOver (baseRing q A) b),
      fullTestedMass f (vectorRead (fun t z=>physicalCut A C Q (graph (restored w t z))) Y) (fun x=>ENNReal.ofReal (χ x))≠⊤) ∧
    (∀(C:Rows b n)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P),
      fullTestedMass f (vectorRead (fun t z=>D.atPoint C t (restored w t z)) Y) (fun x=>ENNReal.ofReal (χ x))≠⊤):=by
  obtain ⟨r,rp,act⟩:=physical_slow_active hq sf w wb v vi A ai
  obtain ⟨s,sp,col⟩:=source_collar w v vi
  refine ⟨min r s,lt_min rp sp,?_⟩
  filter_upwards [act,col] with Y run h
  intro F nz f χ sc nn hc su
  let U:=ball (planeCenter v) (min r s)
  have all(x:Plane)(m:x∈U):=source_holomorphic (q:=q) (k:=k) (b:=b) w Y x h.1 (h.2 x (ball_subset_ball (min_le_right ..) m))
  have af:AnalyticOnNhd ℂ f U:=fun x m=>(all x m).1 A _
  have nf:∀x∈U,f x=0→¬f=ᶠ[𝓝 x]0:=fun x m _=>run x (ball_subset_ball (min_le_left ..) m) F nz
  exact ⟨fun C Q=>honest_test_finite isOpen_ball af (fun x m=>(all x m).2.2.1 A C Q) nf sc nn hc su,
    fun C B P D=>honest_test_finite isOpen_ball af (fun x m=>(all x m).2.2.2 A C B P D) nf sc nn hc su⟩
end EAC.ResultI.Weighted15.Divisor16
end
