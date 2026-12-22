module
public import StrictFreeClockRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Matrix
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.StrictCone.Freeze15.Rows EAC.ResultI.Phase15
variable {n:ℕ}{V:Set (Point n)}
theorem original_sheet_box (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀y∈ball (imagCenter v) r,
      restored w t y∈addClosure V ∧ AnalyticAt ℂ (fun z=>restored w t z) y ∧∀i,lin (rowRead w i) (w.s (t,y))=y i:=by
  let pack(p:ℂ×Vec 2):Vec 3:=Fin.cons p.1 p.2
  have cp:Continuous pack:=by
    apply continuous_pi;intro i;cases i using Fin.cases with
    | zero=>exact continuous_fst
    | succ i=>exact (continuous_apply i).comp continuous_snd
  have eq:pack (0,imagCenter v)=center v:=by
    funext j;cases j using Fin.cases with
    | zero=>exact (boundaryInclusion_head _).symm
    | succ i=>exact (boundaryInclusion_tail _ _).symm
  have conv:Tendsto pack (𝓝 ((0:ℂ),imagCenter v)) (𝓝 (center v)):=eq ▸ cp.continuousAt.tendsto
  have src:=conv.eventually (joint_complex_onBase (Pivot15.additive_prime sf.1.2.1) w base v vi)
  have par:=conv.eventually (joint_parameters w v vi)
  have all:∀ᶠu:ℂ×Vec 2 in 𝓝 ((0:ℂ),imagCenter v),u.1≠0→
      restored w u.1 u.2∈addClosure V ∧ AnalyticAt ℂ (fun z=>restored w u.1 z) u.2 ∧∀i,lin (rowRead w i) (w.s u)=u.2 i:=by
    filter_upwards [src,par,(w.hol _ vi).eventually_analyticAt] with u h b a ne
    have un:unpack (pack u)=u:=by apply Prod.ext;rfl;funext i;change (Fin.cons u.1 u.2:Vec 3) i.succ=u.2 i;simp 
    refine ⟨?_,EACJensen16.OldGrowth.read_analytic w ne a,?_⟩
    · have k:=h (show pack u 0≠0 from ne);change restored w (unpack _).1 (unpack _).2∈_ at k;simpa only [un] using k
    · intro i;have k:=b i;rw [un] at k;exact k
  obtain ⟨r,rp,ok⟩:=Metric.eventually_nhds_iff_ball.mp all
  exact ⟨r,rp,fun t ht tn y hy=>ok (t,y) (by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ht,hy⟩) tn⟩
end EACJensen16.Raw16
end
