module
public import ECCountPhysicalAction16
public import WeightedPhysicalCountedLimit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1250000
open Set Filter Topology Metric Real Function MeasureTheory
open scoped Classical ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
variable {F:ℝ→Plane→ℂ}{S:ℝ→Set Plane}{T:Set Plane}
theorem action_floor (B:∀Y:ℝ,PatchBank (F Y) (S Y))(c:ℂ)(χ:Plane→ℝ)
    (sc:ContDiff ℝ ∞ χ)(cc:HasCompactSupport χ)(tm:MeasurableSet T)(st:tsupport χ⊆T)
    (M:ℝ→ℝ)(H:ℝ→Plane→ℝ)(h f:Plane→ℝ){β:ℝ}(bp:0≤β)
    (geo:∀ᶠY:ℝ in atTop,0<M Y∧(B Y).area T≤ENNReal.ofReal (β*M Y)∧ContinuousOn (H Y) T)
    (track:∀δ>0,∀ᶠY:ℝ in atTop,∀x∈T,|H Y x-f x|≤δ)
    (weak:∀j:Fin 4,∀φ:Plane→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆T→
      (∀ᶠY:ℝ in atTop,Integrable (readFn (B Y) (steps c j) φ) (B Y).paramVolume)∧
      Tendsto (fun Y:ℝ=>projectedRead (B Y) (steps c j) φ/M Y) atTop (𝓝 (limitAct h (steps c j) φ)))
    {a:ℝ}(ap:0<a)(gain:∀δ>0,∃Q:Plane→ℝ,ContDiff ℝ ∞ Q∧(∀x∈T,|Q x-f x|≤δ)∧
      a≤∑j:Fin 4,limitAct h (steps c j) (fun z=>Q z*coeff c χ z j)):
    ∀ᶠY:ℝ in atTop,a/2≤act (B Y) (H Y) χ/M Y:=by
  obtain ⟨k,kp,lev⟩:=spatial_levi_bound (sc.of_le (by decide)) cc
  let δ:=a/(8*(k*β+1))
  have dp:0<δ:=by dsimp [δ];positivity
  have cost:2*δ*k*β≤a/4:=by
    have eq:δ*(8*(k*β+1))=a:=div_mul_cancel₀ a (show 8*(k*β+1)≠0 by positivity)
    nlinarith
  obtain ⟨Q,qs,qd,lower⟩:=gain δ dp
  let test:=fun (j:Fin 4)(p:Plane)=>Q p*coeff c χ p j
  have spec(j):=weak j (test j) (qs.mul (coeff_smooth c sc j)) ((coeff_compact c cc j).mul_left) (by
    apply (closure_minimal _ (isClosed_tsupport χ)).trans st
    intro p nz;by_contra off;exact nz (by simp [test,coeff_off c off j]))
  have lim:Tendsto (fun Y:ℝ=>∑j:Fin 4, projectedRead (B Y) (steps c j) (test j)/M Y) atTop (𝓝 (∑j:Fin 4,limitAct h (steps c j) (test j))):=tendsto_finsetSum _ (fun j _=>(spec j).2)
  have terms:∀ᶠY:ℝ in atTop,∀j:Fin 4,Integrable (readFn (B Y) (steps c j) (test j)) (B Y).paramVolume:=
    Filter.eventually_all.mpr (fun j=>(spec j).1)
  have low:3*a/4<∑j:Fin 4,limitAct h (steps c j) (test j):=lt_of_lt_of_le (by linarith) lower
  filter_upwards [geo,terms,track δ dp,lim.eventually (eventually_gt_nhds low)] with Y data ints near sl
  obtain ⟨mp,area,hm⟩:=data
  obtain ⟨qi,qt⟩:=smooth_action (B Y) c χ Q ints
  have dif(x)(xm:x∈T):|H Y x-Q x|≤2*δ:=by
    have v:|H Y x-Q x|≤|H Y x-f x|+|Q x-f x|:=by simpa only [Real.dist_eq,abs_sub_comm (f x) (Q x)] using dist_triangle (H Y x) (f x) (Q x)
    linarith [near x xm,qd x xm]
  have est:=action_error (B Y) χ (H Y) Q (sc.of_le (by decide)) tm st hm qs.continuous kp (show 0≤2*δ by positivity) (mul_nonneg bp mp.le) lev dif area qi
  have diff:act (B Y) Q χ-act (B Y) (H Y) χ≤(2*δ*k*β)*M Y:=by
    have e:act (B Y) Q χ-act (B Y) (H Y) χ≤|act (B Y) (H Y) χ-act (B Y) Q χ|:=by rw [abs_sub_comm];exact le_abs_self _
    nlinarith [e.trans est]
  rw [←Finset.sum_div,←qt] at sl
  apply (le_div_iff₀ mp).mpr
  linarith [(lt_div_iff₀ mp).mp sl,mul_le_mul_of_nonneg_right cost mp.le]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
