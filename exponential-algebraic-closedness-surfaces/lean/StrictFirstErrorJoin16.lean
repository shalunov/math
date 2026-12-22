module
public import StrictFirstActualHits16
public import WeightedFirstCurrentError16
@[expose] public section
noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Algebra Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16
theorem error_trim (e:Frame){U:Set Plane}(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))
    (G:Plane→ℂ)(χ H:Plane→ℝ)(d:ℝ)(z:ℂ):error e B G χ (U.indicator H) d z=error e B G χ H d z:=by
  unfold error;congr 1;apply integral_congr_ae
  filter_upwards [(B z).volume_mem] with a hit
  have mem:(B z).point a∈(B z).P a.1:=hit.2
  have total:(B z).point a∈regularCurve (equation e z) U:=(B z).total.le (mem_iUnion.mpr ⟨a.1,mem⟩)
  rw [indicator_of_mem total.1]
theorem deficit_meas {T U:Set Plane}(ts:MeasurableSet T)(us:IsOpen U)(tu:T⊆U)
    (G:ℂ→Plane→ℂ)(H:ℂ→Plane→ℝ)(d:ℂ→ℝ)(ε:ℝ)(t:ℂ)(ga:ContinuousOn (G t) U)(ha:ContinuousOn (H t) U):
    MeasurableSet (deficitSet T G H d ε t):=by
  have m:Measurable (U.indicator (G t)):=ga.measurable_piecewise continuousOn_const us.measurableSet
  have k:Measurable (U.indicator (H t)):=ha.measurable_piecewise continuousOn_const us.measurableSet
  have eq:deficitSet T G H d ε t=T∩{x|‖U.indicator (G t) x‖≤exp (U.indicator (H t) x-ε*d t)}:=by
    ext x;by_cases inT:x∈T
    · simp [deficitSet,inT,tu inT]
    · simp [deficitSet,inT]
  rw [eq];exact ts.inter (measurableSet_le m.norm (k.sub measurable_const).exp)
theorem joined_error {a:ℕ}(ap:0<a)(e:Frame){U T:Set Plane}(op:IsOpen U)(ct:IsCompact T)(tu:T⊆U)
    (B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U)){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)
    (nn:∀x,0≤χ x)(st:tsupport χ⊆T)(G:ℂ→Plane→ℂ)(H:ℂ→Plane→ℝ)
    (hol:∀ᶠt:ℂ in 𝓝[≠]0,AnalyticOnNhd ℂ (G t) U ∧ContinuousOn (H t) U)
    (height:∃L>0,∀ᶠt:ℂ in 𝓝[≠]0,∀x∈T,|H t x|≤L*lineScale a t)
    (upper:∀ε>0,∀ᶠt:ℂ in 𝓝[≠]0,∀x∈T,‖G t x‖≤exp (H t x+ε*lineScale a t))
    (small:∀ε>0,∀u>0,∀ᶠt:ℂ in 𝓝[≠]0,(∫⁻z,(B z).area (deficitSet T G H (lineScale a) ε t))≤ENNReal.ofReal u ∧
      (∫⁻z,(B z).darg χ (G t) (deficitSet T G H (lineScale a) ε t))≤ENNReal.ofReal (u*lineScale a t)):
    ∀u>0,∀ᶠt:ℂ in 𝓝[≠]0,(∫⁻z,ENNReal.ofReal |error e B (G t) χ (fun x=>H t x/lineScale a t) (lineScale a t) z|)≤ENNReal.ofReal u:=by
  obtain ⟨L,lp,bd⟩:=height;let d:=lineScale a
  let N:=fun (t:ℂ)=>(U.indicator (fun x=>H t x/d t))
  have big:= (time_separation ap 0).2.1;have good:=big.eventually_gt_atTop 1
  have meas:=hol.mono fun t pair=>And.intro pair.1 (show Measurable (N t) from (pair.2.div_const _).measurable_piecewise continuousOn_const op.measurableSet)
  have run:=first_current_error e op ct.isClosed.measurableSet ct B sc hc nn (st.trans tu) st G N d big meas (L:=L+2) (by linarith)
  have fit(ε:ℝ)(ep:0<ε):∀ᶠt:ℂ in 𝓝[≠]0,∀x∈U∩T,|N t x|≤L+2 ∧‖G t x‖≤exp (d t*(N t x+ε)):=by
    filter_upwards [bd,upper ε ep,good] with t bound upper pos;intro x hx
    have dp:0<d t:=zero_lt_one.trans pos
    have un:N t x=H t x/d t:=indicator_of_mem hx.1 _
    rw [un,abs_div,abs_of_pos dp]
    refine ⟨((div_le_iff₀ dp).mpr (bound x hx.2)).trans (by linarith),?_⟩
    rw [mul_add,mul_div_cancel₀ _ dp.ne',mul_comm (d t) ε];exact upper x hx.2
  suffices done:∀u>0,∀ᶠt:ℂ in 𝓝[≠]0,(∫⁻z,ENNReal.ofReal |error e B (G t) χ (N t) (d t) z|)≤ENNReal.ofReal u by simpa only [N,error_trim] using done
  apply run fit
  · intro ε ep;let ξ:=min 1 ε;have xp:0<ξ:=lt_min zero_lt_one ep
    let E:=deficitSet T G H d ξ
    refine ⟨E,?_,small ξ xp⟩;filter_upwards [hol,bd,good] with t hol b pos
    have dp:0<d t:=zero_lt_one.trans pos
    refine ⟨deficit_meas ct.isClosed.measurableSet op tu G H d ξ t hol.1.continuousOn hol.2,?_,?_⟩
    · intro x hx;have xt:=st hx.1;refine ⟨xt,hx.2.trans (exp_le_exp.mpr ?_)⟩
      have h:=neg_le_of_abs_le (b x xt)
      have xp1:=mul_le_mul_of_nonneg_right (min_le_left 1 ε) dp.le
      change -(L+2)*d t+1≤H t x-ξ*d t;dsimp [ξ];change 1<d t at pos;nlinarith
    · intro x hx notE;have not:¬‖G t x‖≤exp (H t x-ξ*d t):=fun h=>notE ⟨hx.2,h⟩
      have un:N t x=H t x/d t:=indicator_of_mem hx.1 _
      rw [un,mul_sub,mul_div_cancel₀ _ dp.ne'];apply le_trans _ (le_of_lt (lt_of_not_ge not))
      apply exp_le_exp.mpr;have :=mul_le_mul_of_nonneg_right (min_le_right 1 ε) dp.le;dsimp [ξ];nlinarith
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end


