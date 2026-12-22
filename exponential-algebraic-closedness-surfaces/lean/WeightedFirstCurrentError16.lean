module
public import WeightedAffinePLCost16
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem first_current_error {ι:Type*}{l:Filter ι}(e:Frame){U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(ct:IsCompact T)
    (B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U)){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)
    (nn:∀p,0≤χ p)(su:tsupport χ⊆U)(st:tsupport χ⊆T)(G:ι→Plane→ℂ)(H:ι→Plane→ℝ)(D:ι→ℝ)
    (big:Tendsto D l atTop)(hol:∀ᶠt in l,AnalyticOnNhd ℂ (G t) U∧Measurable (H t))
    {L:ℝ}(lp:0≤L)(fit:∀ε>0,∀ᶠt in l,∀x∈U∩T,|H t x|≤L ∧ ‖G t x‖≤Real.exp (D t*(H t x+ε)))
    (tail:∀ε>0,∃E:ι→Set Plane,(∀ᶠt in l,MeasurableSet (E t) ∧ deep (-L*D t) (G t) χ ⊆E t ∧
      ∀x∈U∩T,x∉E t→Real.exp (D t*(H t x-ε))≤‖G t x‖) ∧
      ∀u>0,∀ᶠt in l,(∫⁻z,(B z).area (E t))≤ENNReal.ofReal u ∧
        (∫⁻z,(B z).darg χ (G t) (E t))≤ENNReal.ofReal (u*D t)):
    ∀u>0,∀ᶠt in l,(∫⁻z,ENNReal.ofReal |error e B (G t) χ (H t) (D t) z|)≤ENNReal.ofReal u:=by
  obtain ⟨K,kp,raw⟩:=integrated_pl_cost
  obtain ⟨k,k0,est⟩:=raw sc hc nn
  let V:=∫⁻z,(B z).area T
  have vf:V≠⊤:=by dsimp [V];rw [(integrated_area e op tm B).2];have h:volume (U∩T)≠⊤:=ne_top_of_le_ne_top ct.measure_lt_top.ne (measure_mono inter_subset_right);finiteness
  intro u up
  let ε:=min 1 (u/(4*(k*V.toReal+1)))
  have ep:0<ε:=lt_min zero_lt_one (by positivity)
  have e1:ε≤1:=min_le_left ..
  have eh:ε*(k*V.toReal+1)≤u/4:=by apply (le_div_iff₀ (by positivity)).mp;rw [div_div];exact min_le_right ..
  let s:=u/(2*(K+(2*L+2)*k+1))
  have kpos:0≤K:=zero_le_one.trans kp
  have sp:0<s:=by dsimp [s];positivity
  have sh:s*(K+(2*L+2)*k+1)=u/2:=by dsimp [s];field_simp <;>ring
  obtain ⟨E,low,fee⟩:=tail ε ep
  have inv:Tendsto (fun t=>(D t)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp big
  filter_upwards [hol,big.eventually_gt_atTop 0,fit ε ep,low,fee s sp,inv.eventually (eventually_lt_nhds ep)] with t hg dp hi lo pay di
  have et:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top pay.1
  have c:=est e op tm lo.1 su st B vf et hg.1 (H t) hg.2 dp lp ep.le lo.2.1 hi lo.2.2
  apply c.trans
  calc _≤ ENNReal.ofReal (D t)⁻¹*(ENNReal.ofReal K*ENNReal.ofReal (s*D t))+
      (ENNReal.ofReal ((ε+(D t)⁻¹)*k)*V+ENNReal.ofReal ((2*L+ε+(D t)⁻¹)*k)*ENNReal.ofReal s):=by
          exact add_le_add (mul_le_mul_right (mul_le_mul_right pay.2 _) _) (add_le_add_right (mul_le_mul_right pay.1 _) _)
       _= ENNReal.ofReal ((D t)⁻¹*(K*(s*D t))+(((ε+(D t)⁻¹)*k)*V.toReal+((2*L+ε+(D t)⁻¹)*k)*s)):=by
          simp (disch:=positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_toReal vf]
       _≤_:=by
          apply ENNReal.ofReal_le_ofReal
          rw [show (D t)⁻¹*(K*(s*D t))=K*s by field_simp]
          have e:(D t)⁻¹≤ε:=di.le
          have v:(ε+(D t)⁻¹)*k*V.toReal≤2*ε*(k*V.toReal):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have r:(2*L+ε+(D t)⁻¹)*k*s≤(2*L+2)*k*s:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) k0) sp.le
          nlinarith [v,r,eh,sh]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
