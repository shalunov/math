module
public import WeightedGateToll16
@[expose] public section
noncomputable section
set_option maxHeartbeats 550000
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem small_four_local {ι:Type*}{l:Filter ι}{χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    {U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (f g:ι→Plane→ℂ)(B:∀t,PatchBank (f t) (regularCurve (f t) U))(M A:ι→ℝ)
    (hol:∀ᶠt in l,AnalyticOnNhd ℂ (f t) U∧AnalyticOnNhd ℂ (g t) U∧(∀q∈U,f t q=0→¬f t=ᶠ[𝓝 q]0))
    (pos:∀ᶠt in l,0<M t∧0<A t){b h:ℝ}(bp:0≤b)(hp:0≤h)(tot:∀ᶠt in l,(B t).area T≤ENNReal.ofReal (b*M t))
    (upper:∀ᶠt in l,∀q∈regularCurve (f t) U∩T,‖g t q‖≤Real.exp (h*A t))
    (prior:∀u>0,∃m:ℝ,0≤m∧∀ᶠt in l,(B t).area (T∩depthRegion U (g t) (Real.exp (-m*A t)))≤ENNReal.ofReal (u*M t)):
    ∀ε>0,∃r:ℝ,0<r∧∀γ:ℝ,0<γ→γ≤r→∀ᶠt in l,∀d∈Set.Icc (0:ℝ) 4,∀sq:Bool,
      curvature (B t) χ (potential (g t) (γ/A t) d sq)≤ENNReal.ofReal (ε*M t):=by
  obtain ⟨k,k0,est⟩:=gate_potential_cost sc hc nn
  intro ε ep;let gain:=2*(8+h)+1;have gp:0<gain:=by dsimp [gain];linarith
  let u:=ε/(2*(gain*(4+h)*k+1))
  have val:0<gain*(4+h)*k+1:=by positivity
  have up:0<u:=div_pos ep (mul_pos (by norm_num) val)
  have ub:u*(gain*(4+h)*k+1)=ε/2:=by dsimp [u];field_simp [val.ne'] <;> ring
  obtain ⟨m,mp,old⟩:=prior u up
  let Z:=gain*(max m h)*k*b+1
  have maximum:0≤max m h:=mp.trans (le_max_left ..)
  have zp:0<Z:=by dsimp [Z];positivity
  let r:=min 1 (ε/(2*Z))
  refine ⟨r,lt_min zero_lt_one (div_pos ep (mul_pos (by norm_num) zp)),?_⟩
  intro γ γp γr;have γ1:γ≤1:=γr.trans (min_le_left ..)
  have γb:γ*Z≤ε/2:=by apply (le_div_iff₀ zp).mp;rw [div_div];exact γr.trans (min_le_right ..)
  filter_upwards [pos,hol,tot,upper,old] with t positive ana total ceil prev
  intro d dims sq;let E:=T∩depthRegion U (g t) (Real.exp (-m*A t))
  have Emeas:=depthRegion_meas op ana.2.1.continuousOn (Real.exp (-m*A t))
  have act:=est op ana.1 ana.2.1 ana.2.2 su (B t) tm (tm.inter Emeas) st (c:=γ/A t) (d:=d) (m:=m*A t) (h:=h*A t) (div_pos γp positive.2) dims.1 (mul_nonneg mp positive.2.le) (mul_nonneg hp positive.2.le) ceil (fun q qm avoid=>by
    by_contra! bad
    exact avoid ⟨qm.2,qm.1.1,by simpa [neg_mul] using bad.le⟩) sq
  change _≤_ at act
  have reduce:(γ/A t)*(h*A t)=γ*h:=by field_simp [positive.2.ne'] <;> ring
  have red2:(γ/A t)*max (m*A t) (h*A t)=γ*max m h:=by
    rcases le_total m h with mh|hm
    · rw [max_eq_right mh,max_eq_right (mul_le_mul_of_nonneg_right mh positive.2.le),reduce]
    · rw [max_eq_left hm,max_eq_left (mul_le_mul_of_nonneg_right hm positive.2.le)];field_simp [positive.2.ne'] <;> ring
  simp only [reduce,red2] at act
  let gd:=2*(2*d+γ*h)+1
  have hlim:γ*h≤h:=by simpa using mul_le_mul_of_nonneg_right γ1 hp
  have gdpos:0≤gd:=by dsimp [gd];nlinarith [mul_nonneg γp.le hp,dims.1]
  have gdup:gd≤gain:=by dsimp [gd,gain];linarith [dims.2]
  have high:gd*(d+γ*h)*k*u≤ε/2:=by
    calc _≤gain*(4+h)*k*u:=by have a:0≤d+γ*h:=add_nonneg dims.1 (mul_nonneg γp.le hp);gcongr <;> first | exact dims.2 | exact add_le_add dims.2 hlim | assumption
         _≤_:=by rw [←ub];nlinarith
  have low:gd*(γ*max m h)*k*b≤ε/2:=by
    calc _≤gain*(γ*max m h)*k*b:=by gcongr
         _≤_:=by apply le_trans _ γb;dsimp [Z];nlinarith
  refine act.trans ((add_le_add (mul_le_mul_right total _) (mul_le_mul_right prev _)).trans ?_)
  change ENNReal.ofReal (gd*(γ*max m h)*k)*_+ENNReal.ofReal (gd*(d+γ*h)*k)*_≤_
  have nzD:=dims.1;have nM:=positive.1.le;have non:0≤d+γ*h:=add_nonneg nzD (mul_nonneg γp.le hp)
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal;calc
    _=(gd*(γ*max m h)*k*b+gd*(d+γ*h)*k*u)*M t:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) positive.1.le
theorem small_gate_cost {ι:Type*}{l:Filter ι}{χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    {U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (f g:ι→Plane→ℂ)(B:∀t,PatchBank (f t) (regularCurve (f t) U))(M A:ι→ℝ)
    (hol:∀ᶠt in l,AnalyticOnNhd ℂ (f t) U∧AnalyticOnNhd ℂ (g t) U∧(∀q∈U,f t q=0→¬f t=ᶠ[𝓝 q]0))
    (pos:∀ᶠt in l,0<M t∧0<A t){b h:ℝ}(bp:0≤b)(hp:0≤h)(tot:∀ᶠt in l,(B t).area T≤ENNReal.ofReal (b*M t))
    (upper:∀ᶠt in l,∀q∈regularCurve (f t) U∩T,‖g t q‖≤Real.exp (h*A t))
    (prior:∀u>0,∃m:ℝ,0≤m∧∀ᶠt in l,(B t).area (T∩depthRegion U (g t) (Real.exp (-m*A t)))≤ENNReal.ofReal (u*M t)):
    ∀ε>0,∃r:ℝ,0<r∧∀γ:ℝ,0<γ→γ≤r→∀ᶠt in l,
      let u:=asGate (γ/A t) (g t)
      toll (B t) χ (fun q v=>|curveLevi u q v|)≤ENNReal.ofReal (ε*M t) ∧toll (B t) χ (formEnergy u)≤ENNReal.ofReal (ε*M t):=by
  intro ε ep
  obtain ⟨r,rp,bound⟩:=small_four_local sc hc nn op tm su st f g B M A hol pos bp hp tot upper prior (ε/2) (half_pos ep)
  refine ⟨r,rp,?_⟩;intro γ gp gr
  filter_upwards [bound γ gp gr,hol,pos] with t pay ana a
  have be:=gate_toll op ana.1 ana.2.1 ana.2.2 (B t) sc hc su nn (div_pos gp a.2)
  have mp:=a.1
  have add:ENNReal.ofReal (ε/2*M t)+ENNReal.ofReal (ε/2*M t)=ENNReal.ofReal (ε*M t):=by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
  have total(s:Bool):=add_le_add (pay 4 (by constructor <;> norm_num) s) (pay 3 (by constructor <;> norm_num) s)
  exact ⟨be.1.trans ((total false).trans_eq add),be.2.trans ((total true).trans_eq add)⟩
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
