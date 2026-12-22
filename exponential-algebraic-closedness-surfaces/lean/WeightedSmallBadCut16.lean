module
public import WeightedRealGateJet16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem small_bad_cut {ι:Type*}{l:Filter ι}{χ ψ:Plane→ℝ}
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    (ss:ContDiff ℝ 2 ψ)(hs:HasCompactSupport ψ)(sn:∀p,0≤ψ p)(one:∀p∈tsupport χ,ψ p=1)
    {U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (pu:tsupport ψ⊆U)(pt:tsupport ψ⊆T)
    (f g:ι→Plane→ℂ)(B:∀t,PatchBank (f t) (regularCurve (f t) U))(M A:ι→ℝ)
    (hol:∀ᶠt in l,AnalyticOnNhd ℂ (f t) U∧AnalyticOnNhd ℂ (g t) U∧(∀q∈U,f t q=0→¬f t=ᶠ[𝓝 q]0))
    (pos:∀ᶠt in l,0<M t∧0<A t){b h:ℝ}(bp:0≤b)(hp:0≤h)(tot:∀ᶠt in l,(B t).area T≤ENNReal.ofReal (b*M t))
    (upper:∀ᶠt in l,∀q∈regularCurve (f t) U∩T,‖g t q‖≤Real.exp (h*A t))
    (prior:∀u>0,∃m:ℝ,0≤m∧∀ᶠt in l,(B t).area (T∩depthRegion U (g t) (Real.exp (-m*A t)))≤ENNReal.ofReal (u*M t)):
    ∀ε>0,∃r:ℝ,0<r∧∀γ:ℝ,0<γ→γ≤r→∀ᶠt in l,
      let cut:=badCut χ (γ/A t) (g t)
      (∫⁻x,ENNReal.ofReal |curveLevi cut ((B t).point x) ((B t).vel x)| ∂(B t).paramVolume)≤ENNReal.ofReal (ε*M t):=by
  obtain ⟨k,k0,pay⟩:=bad_cut_mass sc hc nn
  intro ε ep
  let η:=ε/(4*(b+1));have ηp:0<η:=by dsimp [η];positivity
  let price:=2*k^2/η;have pp:0≤price:=by dsimp [price];positivity
  let u:=ε/(4*(k+price+1));have up:0<u:=by dsimp [u];positivity
  obtain ⟨m,m0,old⟩:=prior u up
  obtain ⟨r₁,r₁p,g₁⟩:=small_gate_cost sc hc nn op tm su st f g B M A hol pos bp hp tot upper prior u up
  obtain ⟨r₂,r₂p,g₂⟩:=small_gate_cost ss hs sn op tm pu pt f g B M A hol pos bp hp tot upper prior u up
  let r:=min (min r₁ r₂) (1/(m+1))
  refine ⟨r,lt_min (lt_min r₁p r₂p) (by positivity),?_⟩
  intro γ gp gr
  have g₁':γ≤r₁:=(gr.trans (min_le_left ..)).trans (min_le_left ..)
  have g₂':γ≤r₂:=(gr.trans (min_le_left ..)).trans (min_le_right ..)
  have g₃:γ*(m+1)≤1:=(le_div_iff₀ (by positivity)).mp (gr.trans (min_le_right ..))
  have eta : η*(b+1)=ε/4:=by dsimp [η];field_simp <;>ring
  have uu : u*(k+price+1)=ε/4:=by dsimp [u];field_simp <;>ring
  filter_upwards [pos,hol,tot,old,g₁ γ gp g₁',g₂ γ gp g₂'] with t a h0 total pre e1 e2
  have cp:=div_pos gp a.2
  have bound:=pay op h0.1 h0.2.1 h0.2.2 su tm st (B t) ψ sn one (γ/A t) cp η ηp
  have shift:-2/(γ/A t) ≤ -m*A t:=by
    rw [div_div_eq_mul_div];apply (div_le_iff₀ gp).mpr
    calc _≤ -(m*γ)*A t:=mul_le_mul_of_nonneg_right (by linarith [mul_comm γ m]) a.2.le
         _=_:=by ring
  have sub:T∩depthRegion U (g t) (Real.exp (-2/(γ/A t))) ⊆ T∩depthRegion U (g t) (Real.exp (-m*A t)):=by
    intro q mq;exact ⟨mq.1,mq.2.1,mq.2.2.trans (Real.exp_le_exp.mpr shift)⟩
  have h1:=(measure_mono (μ:=(B t).area) sub).trans pre
  refine bound.trans ((add_le_add (add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right total _)) e1.1) (mul_le_mul_right e2.2 _)).trans ?_)
  change ENNReal.ofReal k * ENNReal.ofReal (u*M t)+ENNReal.ofReal η * ENNReal.ofReal (b*M t)+ENNReal.ofReal (u*M t)+ENNReal.ofReal price * ENNReal.ofReal (u*M t)≤_
  have nnM:=a.1.le
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _=(u*(k+price+1)+η*b)*M t:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (by linarith) nnM
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
