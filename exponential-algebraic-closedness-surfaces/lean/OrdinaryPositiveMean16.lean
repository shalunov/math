module
public import OrdinaryRealOffWall16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
theorem logMean_positive_tail (F:ℝ→ℝ)(fc:Continuous F)(pos:∀t,0≤F t){c:ℝ}(cp:0<c)
    (lb:∀ᶠt in atTop,c≤F t):∀ᶠT in atTop,c/2≤logMean F T:=by
  obtain ⟨a,ha⟩:=eventually_atTop.1 lb
  let b:=max 0 a
  have bn:0≤b:=le_max_left _ _
  filter_upwards [eventually_ge_atTop (2*b+1)] with T ht
  have bt:b≤T:=by linarith
  have tp:0<T:=by linarith
  have one:0≤∫s in 0..b,F s:=intervalIntegral.integral_nonneg bn (fun s _=>pos s)
  have two: (T-b)*c≤∫s in b..T,F s:=by
    calc _=∫s in b..T,c:=by simp [smul_eq_mul]
         _≤_:=intervalIntegral.integral_mono_on bt (intervalIntegrable_const) (fc.intervalIntegrable ..) (fun x hx=>ha x ((le_max_right _ _).trans hx.1))
  have sum:=intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable (μ:=volume) 0 b) (fc.intervalIntegrable b T)
  rw [logMean,←div_eq_inv_mul,le_div_iff₀ tp]
  nlinarith [mul_nonneg (show 0≤T-2*b by linarith) cp.le]
variable {n p d:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}
    {U:Ultrafilter ℕ}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
theorem GramBank.positive_tail (G:GramBank U C A R B)(late:(U:Filter ℕ)≤atTop)(s:Obs p)
    (f:C_c(Vec p,ℝ))(pos:∀x,0≤f x){c:ℝ}(cp:0<c)
    (lb:∀ᶠε in 𝓝[>] (0:ℝ),c≤∫x,f x ∂measureRow C A R B ε (obsRow s)):
    0<∫x,G.D s x*f x ∂G.μ:=by
  let F:=fun t:ℝ=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s)
  let h:=fun x=>(f x:ℂ)
  have hc:Continuous h:=Complex.continuous_ofReal.comp f.continuous
  have hk:HasCompactSupport h:=f.hasCompactSupport.comp_left Complex.ofReal_zero
  have idc (μ:Measure (Vec p)):(∫x,h x ∂μ)=((∫x,f x ∂μ : ℝ):ℂ):=integral_complex_ofReal
  have fc:Continuous F:=by
    have ct:=Complex.continuous_re.comp (G.timeC s h hc hk)
    simpa only [Function.comp_def,idc,Complex.ofReal_re,F] using ct
  have exp0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,Eventually.of_forall (fun t=>Real.exp_pos _)⟩
  have low:=logMean_positive_tail F fc (fun _=>integral_nonneg pos) cp (exp0.eventually lb)
  have rise:Tendsto (fun k:ℕ=>(k:ℝ)+1) U atTop:=(tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop).mono_left late
  have lim:=Complex.continuous_re.continuousAt.tendsto.comp (G.limits s h hc hk)
  have eq(t:ℝ):(complexMean (fun u=>∫x,h x ∂measureRow C A R B (Real.exp (-u)) (obsRow s)) t).re=logMean F t:=by
    simp only [idc,complexMean,F,logMean,intervalIntegral.integral_ofReal,Complex.real_smul,←Complex.ofReal_mul,Complex.ofReal_re]
  have lim':Tendsto (fun k:ℕ=>logMean F ((k:ℝ)+1)) U (𝓝 (∫x,f x ∂G.ν s)):=by
    simp only [Function.comp_def,eq] at lim; simpa only [idc,Complex.ofReal_re] using lim
  rw [G.evalReal s];exact (half_pos cp).trans_le (ge_of_tendsto lim' (rise.eventually low))
end EAC.ResultI.StrictCone.Newton16
end
