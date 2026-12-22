module
public import WeightedDiscTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex MeromorphicOn MeromorphicAt
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem zero_weight {g:ℂ→ℂ}{c:ℂ}{R:ℝ}(an:AnalyticOnNhd ℂ g (closedBall c R))
    (non:∀z∈closedBall c R,meromorphicOrderAt g z≠⊤){x:ℂ}(inc:x∈closedBall c R)(zero:g x=0):
    x∈bank g c R ∧1≤orderAt g c R x:=by
  have h:orderAt g c R x≠0:=by
    rw [orderAt,divisor_apply an.meromorphicOn inc]
    have nt:=non x inc
    have no:analyticOrderAt g x≠0:=fun eq=>(an x inc).analyticOrderAt_eq_zero.mp eq zero
    rw [(an x inc).meromorphicOrderAt_eq] at nt ⊢
    cases e:analyticOrderAt g x <;> simp_all
  exact ⟨(Set.Finite.mem_toFinset _).mpr h,by have m:0≤orderAt g c R x:=an.divisor_nonneg x;omega⟩
theorem flux_cost_of_zero {g:ℂ→ℂ}{c:ℂ}{R:ℝ}{χ:ℂ→ℝ}
    (an:AnalyticOnNhd ℂ g (closedBall c R))(non:∀z∈closedBall c R,meromorphicOrderAt g z≠⊤)
    (sc:ContDiff ℝ 1 χ)(ss:HasCompactSupport χ)(inside:tsupport χ⊆ball c R)(nn:∀z,0≤χ z)
    {x:ℂ}(inc:x∈closedBall c R)(zero:g x=0):
    ENNReal.ofReal (2*Real.pi*χ x)≤∫⁻z,ENNReal.ofReal |testFlux χ g z|:=by
  obtain ⟨xm,xw⟩:=zero_weight an non inc zero
  obtain ⟨it,eq⟩:=tested_divisor an non sc ss inside
  have lb:χ x≤∑a∈bank g c R,(orderAt g c R a:ℝ)*χ a:=by
    calc
      _≤(orderAt g c R x:ℝ)*χ x:=le_mul_of_one_le_left (nn _) (by exact_mod_cast xw)
      _≤_:=Finset.single_le_sum (f:=fun a:ℂ=>(orderAt g c R a:ℝ)*χ a) (fun a _=>mul_nonneg (by exact_mod_cast (show 0≤orderAt g c R a from an.divisor_nonneg a)) (nn a)) xm
  have s0:=le_trans (nn _) lb
  have b:=norm_integral_le_integral_norm (μ:=volume) (testFlux χ g)
  simp only [Real.norm_eq_abs,eq,abs_mul,abs_neg,abs_of_nonneg (show 0≤2*Real.pi by positivity),abs_of_nonneg s0] at b
  rw [←ofReal_integral_eq_lintegral_ofReal it.abs (Filter.Eventually.of_forall (fun _=>abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left lb (by positivity)).trans b)
end EAC.ResultI.Weighted15.Divisor16
end
