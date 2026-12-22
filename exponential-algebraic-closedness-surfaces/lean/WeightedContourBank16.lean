module
public import WeightedLogBank16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- All moments of the genuine root multiset are Cauchy integrals of the
logarithmic derivative. This includes multiple roots at a singular fibre. -/
theorem contour_bank {f h:ℂ→ℂ}{c:ℂ}{r R:ℝ}(rp:0<r)(lt:r<R)
    (af:AnalyticOnNhd ℂ f (closedBall c R))(ah:AnalyticOnNhd ℂ h (closedBall c r))
    (non:∀z∈closedBall c R,meromorphicOrderAt f z≠⊤)
    (clean:∀z∈sphere c r,f z≠0)(inside:∀u∈bank f c R,u∈ball c r):
    (∮ z in C(c,r),h z*logDeriv f z)=
    (2*π*Complex.I:ℂ)*(∑u∈bank f c R,(orderAt f c R u:ℂ)*h u):=by
  obtain ⟨g,ag,aeq⟩:=local_log_bank af non
  let S:=bank f c R;let d:=orderAt f c R
  let V:={z:ℂ| z∈ball c R ∧ f z≠0 ∧ z∉S}
  have vop:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz.1,(af z (ball_subset_closedBall hz.1)).continuousAt.eventually_ne hz.2.1,S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2.2] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have vs:V⊆ball c R:=fun _ hz=>hz.1
  have lfin:ContinuousOn (logDeriv f) V:=fun z hz=>((af z (ball_subset_closedBall hz.1)).deriv.div (af z (ball_subset_closedBall hz.1)) hz.2.1).continuousAt.continuousWithinAt
  have rin:ContinuousOn (fun z=>(∑u∈S,(d u:ℂ)/(z-u))+g z) V:=by
    apply ContinuousOn.add _ (ag.continuousOn.mono (vs.trans ball_subset_closedBall))
    apply continuousOn_finsetSum;intro u hu
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) (fun z hz=>sub_ne_zero.mpr (fun e=>hz.2.2 (e ▸ hu)))
  have point:=Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset vs aeq) vop lfin rin
  have bound:closedBall c r⊆closedBall c R:=closedBall_subset_closedBall lt.le
  have cin:sphere c r⊆V:=by
    intro z hz
    have dis:dist z c=r:=hz
    refine ⟨dis.trans_lt lt,clean z hz,fun m=>?_⟩
    exact (inside z m).ne dis
  let H:=fun u z=>(z-u)⁻¹ • ((d u:ℂ)*h z)
  have ci(u)(hu:u∈S):CircleIntegrable (H u) c r:=by
    apply ContinuousOn.circleIntegrable rp.le
    change ContinuousOn ((fun z:ℂ=>(z-u)⁻¹) • ((fun _:ℂ=>(d u:ℂ)) * h)) _
    apply ContinuousOn.smul _ (continuousOn_const.mul (ah.continuousOn.mono sphere_subset_closedBall))
    apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
    intro z hz;exact sub_ne_zero.mpr (fun eq=>(cin hz).2.2 ((show z=u from eq) ▸ hu))
  have ev(u)(hu:u∈S):(∮z in C(c,r),H u z)=(2*π*Complex.I:ℂ)*((d u:ℂ)*h u):=by
    apply Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (s:=∅) countable_empty (inside u hu)
    · exact continuousOn_const.mul ah.continuousOn
    · intro z hz;exact differentiableAt_const _ |>.mul (ah z (ball_subset_closedBall hz.1)).differentiableAt
  have ga:=fun z (hz:z∈closedBall c r)=>(ah z hz).mul (ag z (bound hz))
  have rem:(∮z in C(c,r),h z*g z)=0:=Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable rp.le (s:=∅) countable_empty (AnalyticOnNhd.continuousOn ga) (fun z hz=>(ga z (ball_subset_closedBall hz.1)).differentiableAt)
  calc
    _= ∮z in C(c,r),(∑u∈S,H u z)+h z*g z:=by
      apply circleIntegral.integral_congr rp.le
      intro z hz;change h z * logDeriv f z = (∑u∈S,H u z)+h z*g z
      rw [point (cin hz)];dsimp only;rw [mul_add,Finset.mul_sum]
      congr 1;apply Finset.sum_congr rfl;intro u _
      simp [H,d,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    _=_:=by
      have ci1:CircleIntegrable (fun z=>∑u∈S,H u z) c r:=CircleIntegrable.fun_sum S ci
      have ci2:CircleIntegrable (fun z=>h z*g z) c r:=((AnalyticOnNhd.continuousOn ga).mono sphere_subset_closedBall |>.circleIntegrable rp.le)
      rw [circleIntegral.integral_add ci1 ci2,circleIntegral.integral_fun_sum ci,rem,add_zero,Finset.mul_sum]
      exact Finset.sum_congr rfl ev
end EAC.ResultI.Weighted15.Divisor16
end
