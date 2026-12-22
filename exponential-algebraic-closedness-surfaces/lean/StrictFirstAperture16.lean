module
public import StrictFirstAffinePrice16
public import StrictFirstPlaneDepth16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Algebra Metric Function MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 EACJensen16 EACJensen16.Raw16
variable {n b:ℕ}{V:Set (Point n)}
theorem flat_hol (w:WeightedContact V)(H:Rows b n)(P:MvPolynomial (RawVars 3 n b) ℂ)(t:ℂ)(y:Plane)
    (h:AnalyticAt ℂ (jointPhysical w) (vecClock (t,y))):AnalyticAt ℂ (flatRead (jointPhysical w) H P t) y:=by
  rw [←reanchor (jointPhysical w) H P (0:Vec n) t]
  exact fiberValue_analytic _ _ _ _ _ _ _ _ h
def oldFlat (w:WeightedContact V)(p:Ring w)(t:ℂ)(x:Plane):ℂ:=clockRead _ p t (jointPhysical w (vecClock (t,x)))
theorem shared_analytic (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→let D:=ball (planeCenter v) (6*R);let W:=closedBall (planeCenter v) (4*R)
      (∀p:Ring w,p≠0→∃m:ℕ,Tendsto (fun t:ℂ=>volume {x∈W|‖oldFlat w p t x‖≤exp (-(m:ℝ)*depth t)}) (𝓝[≠]0) (𝓝 0)) ∧
      ∀ᶠt:ℂ in 𝓝[≠]0,(∀x∈D,AnalyticAt ℂ (jointPhysical w) (vecClock (t,x)))∧(∀p:Ring w,AnalyticOnNhd ℂ (oldFlat w p t) D):=by
  obtain ⟨U,op,ctr,pay⟩:=zero_plane_depth sf w wb v vi
  obtain ⟨l,lp,sub⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds ctr)
  obtain ⟨O,nearO,_,T,_,ana,_⟩:=fixed_ring_neighborhood w v vi
  obtain ⟨s,sp,phys⟩:=static_collar v nearO (univ_mem (f:=𝓝 ((0:ℂ),imagCenter v)))
  refine ⟨min s (l/7),lt_min sp (by positivity),?_⟩;intro R rp rr D W
  have rs:R≤s:=rr.trans (min_le_left ..)
  have wide:W⊆U:=by apply subset_trans _ sub;apply closedBall_subset_ball;have :=rr.trans (min_le_right ..);linarith
  constructor
  · intro p pn;obtain ⟨m,b⟩:=pay p pn;exact ⟨m,b W wide (isCompact_closedBall ..)⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) sp)] with t nt small
    have hit(x)(hx:x∈D):AnalyticAt ℂ (jointPhysical w) (vecClock (t,x)):=by
      apply joint_hol w (vecClock (t,x)) (show t≠0 from nt);apply (ana _ _).1
      apply (phys (show ‖t‖≤s from (show ‖t‖<s by simpa using small).le) x _).1
      exact ball_subset_closedBall ((ball_subset_ball (by linarith : 6*R≤9*s)) hx)
    refine ⟨hit,?_⟩;intro p x hx
    obtain ⟨P,rd⟩:=(encOn.clockMark (addClosure V) (noneRows n) p).flat w
    have eq:flatRead (jointPhysical w) (noneRows n) P t=oldFlat w p t:=funext (rd t)
    exact eq ▸ flat_hol w _ _ _ _ (hit x hx)
end EAC.ResultI.Weighted15.Divisor16
end


