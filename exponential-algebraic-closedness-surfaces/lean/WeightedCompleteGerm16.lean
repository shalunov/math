module
public import WeightedFramedDiscs16
public import WeightedSmoothOrderRead16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:ℂ × ℂ→ℂ}{b c:ℂ}
theorem DiscAtlas.complete_germ (A:DiscAtlas F b c)(an:AnalyticAt ℂ F (b,c))
    (trans:¬(fun z=>F (b,z)) =ᶠ[𝓝 c] 0)(U:Fin A.size→Set ℂ)(nb:∀i,U i∈𝓝 0):
    ∀ᶠq in 𝓝 (b,c), F q=0→ q=(b,c) ∨
      ∃i t,t∈rootDisc A.h (A.e i) \ {0} ∧ t∈U i ∧ A.φ i t=q:=by
  choose μ hp sm using fun i=>Metric.mem_nhds_iff.mp (nb i)
  have e(i:Fin A.size):0<(μ i)^(A.e i):=pow_pos (hp i) _
  have ne(i:Fin A.size):∀ᶠq:ℂ × ℂ in 𝓝 (b,c),q.1∈ball b ((μ i)^(A.e i)):=
    continuous_fst.continuousAt.eventually (ball_mem_nhds _ (e i))
  obtain ⟨r,R,rp,larg,_,_,_,_,_,vertical⟩:=centered_collar an trans
  have fR:∀ᶠq:ℂ × ℂ in 𝓝 (b,c),q.1∈ball b (Real.exp A.h):=continuous_fst.continuousAt.eventually (ball_mem_nhds _ (Real.exp_pos _))
  have vR:∀ᶠq:ℂ × ℂ in 𝓝 (b,c),q.2∈closedBall c (min R A.R):=
    continuous_snd.continuousAt.eventually (closedBall_mem_nhds _ (lt_min (rp.trans larg) A.Rpos))
  filter_upwards [fR,vR,Filter.eventually_all.mpr ne] with q fst snd inner
  intro zero
  by_cases hit:q.1=b
  · left;exact Prod.ext hit (vertical _ (closedBall_subset_closedBall (min_le_left ..) snd) (by simpa only [←hit,Prod.mk.eta] using zero))
  right;obtain ⟨i,t,td,read⟩:=A.total _ ⟨fst,hit⟩ _ (closedBall_subset_closedBall (min_le_right ..) snd) zero
  refine ⟨i,t,td,sm i ?_,read⟩
  change A.φ i t=q at read
  have tm:=inner i;rw [←read] at tm
  change dist (b+t^(A.e i)) b < (μ i)^(A.e i) at tm
  rw [dist_eq_norm,add_sub_cancel_left,norm_pow] at tm
  rw [mem_ball,dist_zero_right]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (hp i).le (A.epos i).ne').mp tm
end EAC.ResultI.Weighted15.Divisor16
end
