module
public import WeightedPencilTwoBound16
public import ECCountOriginalBadSmall16
@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
def pencilMass (c:ℂ)(f:Plane→ℂ)(T:Set Plane):ℝ≥0∞:=
    ∫⁻z,fullTestedMass (equation (shear c) z) f (T.indicator (fun _=>1))
theorem pencilMass_mono (c:ℂ)(f:Plane→ℂ){S T:Set Plane}(inc:S⊆T):pencilMass c f S≤pencilMass c f T:=by
  apply lintegral_mono;intro z;apply ENNReal.tsum_le_tsum;intro p;apply mul_le_mul_left
  by_cases m:p∈S
  · simp [m,inc m]
  · simp [m]
theorem control_from_pencils (w:WeightedContact V)(A:Rows k n)(f:ℂ→Vec 2→ℂ)(v:Fin 2→ℝ){s:ℝ}(sp:0<s)(c:ℂ):
    let U:=ball (planeCenter v) (5*(3*s));let W:=closedBall (planeCenter v) (4*(3*s))
    let F:=vectorRead f
    (∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (F Y) U∧∀p∈U,¬F Y=ᶠ[𝓝 p]0)→
    (∀d∈({c,c+1}:Set ℂ),∃b:ℝ,0≤b∧∀ᶠY:ℝ in atTop,pencilMass d (F Y) W≤ENNReal.ofReal (b*Y^w.a))→
    (∀m:Presentation n k,properDepth (q:=q) A m→∀ᶠY:ℝ in atTop,ContinuousOn (vectorRead (fixedMark w A m) Y) U)→
    (∀m:Presentation n k,properDepth (q:=q) A m→∀d∈({c,c+1}:Set ℂ),∀u>0,∃γ:ℝ,∀ᶠY:ℝ in atTop,
       pencilMass d (F Y) (W∩depthRegion U (vectorRead (fixedMark w A m) Y) (exp (-(γ*Y^w.a))))≤ENNReal.ofReal (u*Y^w.a))→
    firstControl (q:=q) w A f v s:=by
  intro U W F active tot reg small
  obtain ⟨B,coord⟩:=original_coord_bank F (U:=U) measurableSet_ball
  obtain ⟨C,cp,est⟩:=two_bank_bound c
  obtain ⟨b0,bp0,t0⟩:=tot c (by simp)
  obtain ⟨b1,bp1,t1⟩:=tot (c+1) (by simp)
  have inc:W⊆U:=closedBall_subset_ball (by linarith)
  refine ⟨B,coord,⟨C*(b0+b1),by positivity,?_⟩,?_⟩
  · filter_upwards [active,t0,t1,eventually_gt_atTop (0:ℝ)] with Y ay b c' yp
    have pay:=est isOpen_ball ay.1 (fun p m _=>ay.2 p m) (B Y) measurableSet_closedBall inc
    refine pay.trans ((mul_le_mul_right (add_le_add b c') _).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul cp.le];apply ENNReal.ofReal_le_ofReal;ring_nf;exact le_rfl
  · intro m hist u up
    let j:=u/(2*C);have jp:0<j:=by dsimp [j];positivity
    have ex:2*j*C=u:=by dsimp [j];field_simp <;>ring
    obtain ⟨g0,v0⟩:=small m hist c (by simp) j jp
    obtain ⟨g1,v1⟩:=small m hist (c+1) (by simp) j jp
    refine ⟨max g0 g1,?_⟩
    filter_upwards [active,reg m hist,v0,v1,eventually_gt_atTop (0:ℝ)] with Y ay co q0 q1 yp
    let E:=fun g:ℝ=>W∩depthRegion U (vectorRead (fixedMark w A m) Y) (exp (-(g*Y^w.a)))
    let g:=max g0 g1
    have mt:MeasurableSet (E g):=measurableSet_closedBall.inter (depthRegion_meas isOpen_ball co _)
    have mono{a b:ℝ}(le:a≤b):E b⊆E a:=fun _ m=>⟨m.1,m.2.1,m.2.2.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right le (by positivity))))⟩
    have pay:=est isOpen_ball ay.1 (fun p m _=>ay.2 p m) (B Y) mt (fun _ h=>h.2.1)
    have A0:=(pencilMass_mono c (F Y) (mono (le_max_left g0 g1))).trans q0
    have A1:=(pencilMass_mono (c+1) (F Y) (mono (le_max_right g0 g1))).trans q1
    refine pay.trans ((mul_le_mul_right (add_le_add A0 A1) _).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul cp.le];apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by rw [←ex];ring)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
