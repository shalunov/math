module
public import WeightedGraphCover16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeromorphicOn
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
def punctDisc (b:ℂ)(ρ:ℝ):Set ℂ:=ball b ρ \ {b}
theorem punctDisc_open (b:ℂ)(ρ:ℝ):IsOpen (punctDisc b ρ):=isOpen_ball.sdiff isClosed_singleton
def rootBank (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(w:ℂ):Finset ℂ:=bank (fun z=>F (w,z)) c R
/-- The true punctured plane-analytic curve, retaining every distinct branch, even
when the original equation has a repeated factor generically. -/
theorem prepared_cover {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0){b:ℂ}(hb:b∈U):
    ∃ρ:ℝ,0<ρ ∧ ball b ρ ⊆ U ∧ ∃m:ℕ,
      (∀w∈punctDisc b ρ,(rootBank F c R w).card=m) ∧
      IsCoveringMap (graphProj (fun w:punctDisc b ρ=>rootBank F c R w.val)):=by
  obtain ⟨m,hm⟩:=punctured_rank op rp lt an gap hb
  obtain ⟨T,hT,inc⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
  obtain ⟨ρ,pos,sm⟩:=Metric.mem_nhds_iff.mp (inter_mem hT (op.mem_nhds hb))
  let X:=punctDisc b ρ
  have xo:IsOpen X:=punctDisc_open _ _
  have card:∀w∈X,(rootBank F c R w).card=m:=fun w hw=>inc ⟨(sm hw.1).1,hw.2⟩
  refine ⟨ρ,pos,fun w hw=>(sm hw).2,m,card,?_⟩
  intro w
  have same:∀ᶠt in 𝓝 w.val,(rootBank F c R t).card=(rootBank F c R w.val).card:=
    by filter_upwards [xo.mem_nhds w.2] with t ht;exact (card _ ht).trans (card _ w.2).symm
  obtain ⟨s,_,ev⟩:=local_distinct_sheets op rp lt an gap (sm w.2.1).2 same
  obtain ⟨N,sub,opN,wn⟩:=_root_.mem_nhds_iff.mp ev
  let s':=(fun (i:rootBank F c R w.val) (p:X)=>s i p.val)
  let Q: Set X:=Subtype.val ⁻¹' N
  have hct(i):ContinuousOn (s' i) Q:=
    ((show AnalyticOnNhd ℂ (s i) N from fun t ht=>(sub ht).1 i).continuousOn).comp continuous_subtype_val.continuousOn (fun _ h=>h)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=↥(rootBank F c R w.val))
  exact graph_even _ (opN.preimage continuous_subtype_val) (show w∈Q from wn) s' hct
    (fun p hp=>(sub hp).2.1) (fun p hp=>(sub hp).2.2)
end EAC.ResultI.Weighted15.Divisor16
end
