module
public import StrictNormalUnit15
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.Freeze15
variable {d:ℕ}

/-- The common order concerns the JOINT germ before the parameter is
frozen. It is finite: restrict to a complex line through the center
whose restriction has nonzero germ. -/
def DividesAt (f:Vec d→ℂ) (x:Vec d) (j:Fin d) (k:ℕ):Prop :=
  ∃g:Vec d→ℂ,AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝 x,f z=(z j)^k*g z

theorem bounded_axis_order (f:Vec d→ℂ) (x:Vec d) (j:Fin d) (xj:x j=0) (an:AnalyticAt ℂ f x)
    (non:¬ f=ᶠ[𝓝 x] (fun _=>0)) : ∃N:ℕ,∀k,DividesAt f x j k→k≤N := by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
  have fr:∃ᶠ z in 𝓝 x, f z≠0 := by
    intro no;apply non
    filter_upwards [no] with z hz;exact not_not.mp hz
  obtain ⟨b,fb,br⟩:=(fr.and_eventually (ball_mem_nhds x (by positivity : 0<r/2))).exists
  let q (t:ℂ):=x+t • (b-x)
  have qa (t:ℂ):AnalyticAt ℂ q t:=analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have q0:q 0=x:=by simp [q]
  have q1:q 1=b:=by simp [q]
  have iq {t:ℂ} (ht:t∈ball 0 2) : q t∈ball x r := by
    have qd : dist (q t) x = ‖t‖*dist b x := by simp [q,dist_eq_norm,norm_smul]
    rw [mem_ball,qd]
    have nt:=mem_ball_zero_iff.mp ht
    nlinarith [show dist b x < r/2 from br, norm_nonneg t, dist_nonneg (x:=b) (y:=x)]
  let g:=f ∘ q
  have ga:AnalyticOnNhd ℂ g (ball 0 2):=fun t ht=>(inside (iq ht)).comp (qa t)
  have zeroIn:(0:ℂ)∈ball 0 2:=mem_ball_self (by norm_num)
  have oneIn:(1:ℂ)∈ball 0 2:=by simp
  have ag:=ga 0 zeroIn
  have g_nz:analyticOrderAt g 0≠⊤:=by
    intro top
    have eq:=ga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0:ℂ) 2).isPreconnected zeroIn (analyticOrderAt_eq_top.mp top) oneIn
    exact fb (by simpa [g,q1] using eq)
  refine ⟨analyticOrderNatAt g 0,?_⟩
  rintro k ⟨u,au,fac⟩
  have tg:Tendsto q (𝓝 0) (𝓝 x) := q0 ▸ (qa 0).continuousAt.tendsto
  have L : (k:ℕ∞)≤analyticOrderAt g 0 := (natCast_le_analyticOrderAt ag).2
    ⟨fun t=>(b j)^k*u (q t),analyticAt_const.fun_mul ((q0 ▸ au).comp (qa 0)),by
      filter_upwards [tg.eventually fac] with t ht
      change f (q t) = (t-0)^k • _
      rw [ht];simp [q,xj,mul_pow,mul_assoc,smul_eq_mul]⟩
  rw [←Nat.cast_analyticOrderNatAt g_nz] at L
  exact_mod_cast L

/-- Divide off the maximal vertical power. The trace of the remaining
analytic factor is a nonzero germ on the central hyperplane, although it
is allowed to vanish at the starting point itself. -/
theorem maximal_axis_factor (f:Vec d→ℂ) (x:Vec d) (j:Fin d) (xj:x j=0) (an:AnalyticAt ℂ f x)
    (non:¬ f=ᶠ[𝓝 x] (fun _=>0)) :
    ∃k:ℕ,∃g:Vec d→ℂ,AnalyticAt ℂ g x ∧ (∀ᶠ z in 𝓝 x,f z=(z j)^k*g z) ∧
      ¬(∀ᶠ z in 𝓝 x,z j=0→g z=0) := by
  classical
  obtain ⟨N,bound⟩:=bounded_axis_order f x j xj an non
  let k:=Nat.findGreatest (DividesAt f x j) N
  have zero:DividesAt f x j 0:=⟨f,an,by simp⟩
  obtain ⟨u,au,eq⟩:=Nat.findGreatest_spec (Nat.zero_le N) zero
  refine ⟨k,u,au,eq,?_⟩
  intro vanish
  obtain ⟨v,av,fact⟩:=Atlas15.divide_axis_at u x j au xj vanish
  have ne:DividesAt f x j (k+1):=⟨v,av,by
    filter_upwards [eq,fact] with t et ft;rw [et,ft,pow_succ,mul_assoc]⟩
  exact (Nat.not_succ_le_self k) (Nat.le_findGreatest (bound _ ne) ne)

end EAC.ResultI.StrictCone.Freeze15
end
