module
public import ECCountPhysicalPriorMask16
public import ECCountTrueDeficitSet16
public import ECCountPhysicalWidth16
public import ECCountPlaneRoot16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 Block16 EACJensen16.OldGrowth
variable {n k b:ℕ}{V:Set (Point n)}
def chartClock (Y:ℝ):ℂ:=((Y⁻¹:ℝ):ℂ)
theorem chartClock_tendsto:Tendsto chartClock atTop (𝓝[≠] (0:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · change Tendsto (Complex.ofReal ∘ fun r:ℝ=>r⁻¹) atTop (𝓝 0)
    simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hp;change ((Y⁻¹:ℝ):ℂ)≠0;exact_mod_cast inv_ne_zero hp.ne'
theorem chartClock_spec {Y:ℝ}(hp:0<Y):‖chartClock Y‖=Y⁻¹:=by simp [chartClock,abs_of_pos hp]
def sourceHeight (w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(hn:S.Nonempty)(Y:ℝ)(x:Plane):ℝ:=
  newtonMax S hn (addMap C (restored w (chartClock Y) (pairVec x)))/Y^w.b
def vectorRead (R:ℂ→Vec 2→ℂ)(Y:ℝ)(x:Plane):ℂ:=R (chartClock Y) (pairVec x)
def properDepth {K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}(A:Rows k n)(P:Presentation n k):Prop:=
  P.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0
def guardedDeficit (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    (S:Finset (Row b))(m:Presentation n k)(f R:ℂ→Vec 2→ℂ)(r:ℝ):Prop:=
  ∀ε>0,∃δ>0,∀γ:ℝ,∀ᶠY:ℝ in atTop,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→Y=‖t‖⁻¹→∀x∈ball (imagCenter v) r,
  exp (-(γ*Y^w.a))≤‖fixedMark w A m t x‖→f t x=0→
  ∃α∈S,let H:=(lin α (addMap C (restored w t x))).re
    (∀i∈S,(lin i (addMap C (restored w t x))).re≤H)∧
    (‖R t x‖≤exp (H-ε*Y^w.b)→∃y:Vec 2,dist y x≤exp (-(δ*Y^w.b))∧ f t y=0∧R t y=0∧∀ᶠu in 𝓝 y,f t u=0→R t u=0→u=y)
def isolatedOnDeficit (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    (S:Finset (Row b))(hn:S.Nonempty)(p:Presentation n k)(f R:ℂ→Vec 2→ℂ)(r:ℝ):Prop:=
  ∀ε>0,∃δ>0,∀γ:ℝ,∀ᶠY:ℝ in atTop,∀(T U:Set Plane),T⊆ball (planeCenter v) r→
  ∀x∈deficitSet T (vectorRead R Y) (sourceHeight w C S hn Y) (Y^w.b) ε ∩regularCurve (vectorRead f Y) U,
  exp (-(γ*Y^w.a))<‖vectorRead (fixedMark w A p) Y x‖→
  ∃y:Plane,dist x y≤exp (-(δ*Y^w.b))∧vectorRead f Y y=0∧vectorRead R Y y=0∧
    ∀ᶠu in 𝓝 y,vectorRead f Y u=0→vectorRead R Y u=0→u=y
theorem guarded_into_isolated (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    {S:Finset (Row b)}(hn:S.Nonempty){p m:Presentation n k}{f R:ℂ→Vec 2→ℂ}{r s c:ℝ}(hr:0<r)(hs:0<s)
    (eq:∀t∈ball (0:ℂ) s,t≠0→∀x∈ball (imagCenter v) s,f t x=0→∀γ:ℝ,
      exp (-(γ*scale w.a (t,x)))≤‖fixedMark w A p t x‖→exp (-((γ+c)*scale w.a (t,x)))≤‖fixedMark w A m t x‖)
    (get:guardedDeficit w v A C S m f R r):isolatedOnDeficit w v A C S hn p f R (min r s):=by
  intro ε ep
  obtain ⟨δ,dp,force⟩:=get ε ep
  refine ⟨δ,dp,?_⟩;intro γ
  have time:Tendsto chartClock atTop (𝓝 (0:ℂ)):=(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1
  filter_upwards [force (γ+c),eventually_gt_atTop (1:ℝ),time.eventually (ball_mem_nhds _ (lt_min hr hs))] with Y run big tsmall
  intro T U sub x meet cut
  have yp:0<Y:=zero_lt_one.trans big
  have tn:chartClock Y≠0:=norm_pos_iff.mp ((chartClock_spec yp).symm ▸ inv_pos.mpr yp)
  have timele:‖chartClock Y‖≤1:=by rw [chartClock_spec yp];exact inv_le_one_of_one_le₀ big.le
  have timeeq:Y=‖chartClock Y‖⁻¹:=by rw [chartClock_spec yp,inv_inv]
  have xa:pairVec x∈ball (imagCenter v) (min r s):=by
    rw [←pairVec_center];exact (pairVec_dist _ _).trans_lt (sub meet.1.1)
  have fz:f (chartClock Y) (pairVec x)=0:=meet.2.2.1
  have st:scale w.a (chartClock Y,pairVec x)=Y^w.a:=by simp [scale,chartClock_spec yp]
  have mark:=eq _ (ball_subset_ball (min_le_right ..) tsmall) tn _ (ball_subset_ball (min_le_right ..) xa) fz γ
  rw [st] at mark
  obtain ⟨α,αs,maximal,hit⟩:=run _ (ball_subset_ball (min_le_left ..) tsmall) tn timele timeeq _ (ball_subset_ball (min_le_left ..) xa) (mark cut.le) fz
  let y:=addMap C (restored w (chartClock Y) (pairVec x))
  have heq:newtonMax S hn y=(lin α y).re:=le_antisymm (Finset.sup'_le _ _ maximal) (Finset.le_sup' (f:=fun i=>(lin i y).re) αs)
  have low:=meet.1.2
  change ‖R (chartClock Y) (pairVec x)‖≤exp (Y^w.b*(newtonMax S hn y/Y^w.b-ε)) at low
  rw [heq,show Y^w.b*((lin α y).re/Y^w.b-ε)=(lin α y).re-ε*Y^w.b by field_simp <;>ring] at low
  exact pair_root_transfer _ _ x _ (hit low)
end EAC.ResultI.Weighted15.Divisor16
end
