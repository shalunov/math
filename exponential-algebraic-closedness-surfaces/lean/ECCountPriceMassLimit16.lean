module
public import ECCountPhysicalNewtonUpper16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open StrictCone EACJensen16.Raw16
variable {b n:ℕ}{V:Set (Point n)}
def originalMassLimit (w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(f g:ℂ→Vec 2→ℂ)(U:Set Plane)
    (B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ):Prop:=
  Tendsto (fun Y:ℝ=>((2*Real.pi)*(fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun q=>ENNReal.ofReal (χ q))).toReal/Y^w.b-
    ∫x,sourceHeight w C S ne Y ((B Y).point x)*curveLevi χ ((B Y).point x) ((B Y).vel x) ∂(B Y).paramVolume)/Y^w.a) atTop (𝓝 0)
theorem price_into_mass_limit (w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(f g:ℂ→Vec 2→ℂ)
    {U T:Set Plane}(Uo:IsOpen U)(Tm:MeasurableSet T)(Tu:T⊆U)
    (B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ)
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀q,0≤χ q)(supp:tsupport χ⊆T)
    (hol:∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead g Y) U∧
      (∀x∈U,vectorRead f Y x=0→¬vectorRead f Y=ᶠ[𝓝 x]0)∧ContinuousOn (sourceHeight w C S ne Y) T)
    {β L:ℝ}(bp:0≤β)(lp:0≤L)(tot:∀ᶠY:ℝ in atTop,(B Y).area T≤ENNReal.ofReal (β*Y^w.a))
    (bound:∀ᶠY:ℝ in atTop,∀x∈T,|sourceHeight w C S ne Y x|≤L)
    (upper:∀ε>0,∀ᶠY:ℝ in atTop,∀x∈T,‖vectorRead g Y x‖≤exp (Y^w.b*(sourceHeight w C S ne Y x+ε)))
    (fee:deficitFee w C S ne f g U T B χ):originalMassLimit w C S ne f g U B χ:=by
  classical
  let H:=sourceHeight w C S ne
  let H':=fun Y:ℝ=>if ContinuousOn (H Y) T then T.piecewise (H Y) 0 else (fun _:Plane=>(0:ℝ))
  have hm(Y:ℝ):Measurable (H' Y):=by
    by_cases c:ContinuousOn (H Y) T
    · simpa only [H',if_pos c] using c.measurable_piecewise (g:=0) continuousOn_const Tm
    · simpa only [H',if_neg c] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:Plane=>(0:ℝ)))
  have agree:∀ᶠY in atTop,EqOn (H' Y) (H Y) T:=hol.mono fun Y a x hx=>by
    have c:ContinuousOn (H Y) T:=a.2.2.2
    simpa only [H',if_pos c] using piecewise_eq_of_mem T (H Y) (0:Plane→ℝ) hx
  have dt:=tendsto_pow_atTop (α:=ℝ) (w.pos.trans w.gap).ne'
  have mp:∀ᶠY:ℝ in atTop,0<Y^w.a:=(eventually_gt_atTop 0).mono (fun _ h=>pow_pos h _)
  have o:=moving_action sc hc nn Uo Tm (supp.trans Tu) supp (vectorRead f) (vectorRead g) H' hm B
    (fun Y=>Y^w.a) (fun Y=>Y^w.b) mp dt (hol.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩) bp (show 0≤L+2 by linarith) tot
  have fit:∀ε>0,∀ᶠY:ℝ in atTop,∀x∈regularCurve (vectorRead f Y) U∩T,
      |H' Y x|≤L+2∧‖vectorRead g Y x‖≤exp (Y^w.b*(H' Y x+ε)):=by
    intro ε ep;filter_upwards [bound,upper ε ep,agree] with Y h u a;intro x hx;rw [a hx.2]
    exact ⟨(h x hx.2).trans (by linarith),u x hx.2⟩
  have tail(ε:ℝ)(ep:0<ε):=fee (min 1 ε) (lt_min zero_lt_one ep)
  have raw:=o fit (by
    intro ε ep
    let e:=min 1 ε
    have epos:0<e:=lt_min zero_lt_one ep
    let E:=fun Y=>deficitSet T (vectorRead g Y) (H Y) (Y^w.b) e
    let M:=fun Y=>if MeasurableSet (E Y) then E Y else ∅
    have mg:∀ᶠY in atTop,MeasurableSet (E Y):=hol.mono fun Y h=>deficitSet_measurable Tm (h.2.1.continuousOn.mono Tu) h.2.2.2 _ _
    refine ⟨M,fun Y=>by by_cases m:MeasurableSet (E Y) <;>simp [M,m],?_,?_⟩
    · filter_upwards [bound,agree,mg,dt.eventually_ge_atTop 1] with Y h a m big
      rw [show M Y=E Y from if_pos m]
      obtain ⟨inc,low⟩:=deficit_payment_fields (g:=vectorRead g Y) (H:=H Y) supp
        (fun q hq=>(abs_le.mp (h q hq)).1) big (min_le_left 1 ε)
      refine ⟨inc,?_⟩;intro x hx out
      rw [a hx.2];apply le_trans _ (low x hx.2 out)
      apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans big)
      exact sub_le_sub_left (min_le_right ..) _
    · intro u up;filter_upwards [tail ε ep u up,mg] with Y h m
      simpa only [M,if_pos m,E,e,H] using h)
  apply raw.congr'
  filter_upwards [agree] with Y a
  congr 2
  apply integral_congr_ae;apply ae_of_all;intro x
  change H' Y ((B Y).point x)*_ = H Y ((B Y).point x)*_
  by_cases hx:(B Y).point x∈T
  · rw [a hx]
  · rw [levi_off (fun h=>hx (supp h)),mul_zero,mul_zero]
end EAC.ResultI.Weighted15.Divisor16
end
