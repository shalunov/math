module
public import StrictPhysicalOldMarks16
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {n k:ℕ}{V:Set (Point n)}
theorem read_analytic (w:WeightedContact V){t:ℂ}{u:Vec 2}(tn:t≠0)(h:AnalyticAt ℂ w.s (t,u)):
    AnalyticAt ℂ (fun b=>reading w (t,b)) u:=by
  apply analyticAt_pi_iff.mpr;intro i
  change AnalyticAt ℂ (fun z:Vec 2=>∑j,(w.H i j:ℂ)*(w.s (t,z) j/t^scaleWeights w j)) u
  apply Finset.univ.analyticAt_fun_sum;intro j _
  have an:=((analyticAt_pi_iff.mp h) j).comp (f:=fun z=>(t,z)) (analyticAt_const.prod analyticAt_id)
  exact analyticAt_const.mul (an.div_const (c:=t^scaleWeights w j))
theorem mark_analytic (w:WeightedContact V){t:ℂ}{u:Vec 2}(tn:t≠0)(h:AnalyticAt ℂ w.s (t,u))
    (A:Rows k n)(P:Presentation n k):AnalyticAt ℂ (fun z=>ambientRead A P t (reading w (t,z))) u:=by
  have an:=read_analytic w tn h
  have ea:AnalyticAt ℂ (fun z=>EAC.expo (reading w (t,z))) u:=analyticAt_pi_iff.mpr (fun i=>((analyticAt_pi_iff.mp an) i).cexp)
  have graph:=an.prod ea
  have slot(i:Slots n k):AnalyticAt ℂ (fun z=>signals (EAC.graph (reading w (t,z))) (labels A i)) u:=
    analytic_signal graph (expo_torus _) (labels A i)
  induction P using Polynomial.induction_on' with
  | add f g a b=>simpa only [ambientRead,eval₂_add,Pi.add_def] using a.add b
  | monomial m c=>
    have an:=analytic_eval_family (f:=fun z=>signals (EAC.graph (reading w (t,z)))∘labels A) slot c
    simpa only [ambientRead,eval₂_monomial,Pi.mul_def] using an.mul (analyticAt_const (v:=t^m))
theorem bounded_derivative {E F:Type}[NormedAddCommGroup E][NormedSpace ℂ E][NormedAddCommGroup F][NormedSpace ℂ F]
    {v:E}{r B:ℝ}(rp:0<r){f:E→F}(a:AnalyticOnNhd ℂ f (ball v (2*r)))(bd:∀x∈ball v (2*r),‖f x‖≤B):
    ∀x∈ball v r,‖fderiv ℂ f x‖≤2*B/r:=by
  intro x hx
  have incl:ball x r⊆ball v (2*r):=by
    intro y hy;apply mem_ball.mpr;have:=dist_triangle y x v;linarith [mem_ball.mp hx,mem_ball.mp hy]
  have self:=incl (mem_ball_self rp)
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((a.mono incl).differentiableOn) _ rp
  intro y hy;rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le ..).trans (by linarith [bd x self,bd y (incl hy)])
theorem bounded_two_derivatives {E F:Type}[NormedAddCommGroup E][NormedSpace ℂ E][NormedAddCommGroup F][NormedSpace ℂ F][CompleteSpace F]
    {v:E}{r B:ℝ}(rp:0<r){f:E→F}(a:AnalyticOnNhd ℂ f (ball v (4*r)))(bd:∀x∈ball v (4*r),‖f x‖≤B):
    ∀x∈ball v r,‖fderiv ℂ f x‖≤B/r ∧‖fderiv ℂ (fderiv ℂ f) x‖≤2*B/r^2:=by
  have eq:2*(2*r)=4*r:=by ring
  have d:=bounded_derivative (r:=2*r) (by positivity) (eq.symm ▸ a) (eq.symm ▸ bd)
  have dd:AnalyticOnNhd ℂ (fderiv ℂ f) (ball v (2*r)):=fun x hx=>
    (a x (ball_subset_ball (by linarith : 2*r≤4*r) hx)).fderiv
  have da:∀x∈ball v (2*r),‖fderiv ℂ f x‖≤B/r:=fun x hx=>(d x hx).trans (by field_simp;linarith)
  intro x hx;refine ⟨da x (ball_subset_ball (by linarith) hx),?_⟩
  exact (bounded_derivative rp dd da x hx).trans (by field_simp;linarith)
end EACJensen16.OldGrowth
end
