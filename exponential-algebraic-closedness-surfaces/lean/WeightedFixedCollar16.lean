module
public import WeightedSameApertureControl16
public import WeightedPhysicalDepthCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
def planeCenter (v:Fin 2→ℝ):Plane:=((imagCenter v) 0,(imagCenter v) 1)
theorem pairVec_center (v:Fin 2→ℝ):pairVec (planeCenter v)=imagCenter v:=by funext i;fin_cases i <;>rfl
theorem clock_center (v:Fin 2→ℝ):vecClock (0,planeCenter v)=Freeze15.center v:=by funext i;fin_cases i <;>rfl
theorem pair_cont : Continuous pairVec:=by
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_fst
  · exact continuous_snd
theorem static_collar (v:Fin 2→ℝ){O:Set (Vec 3)}{U:Set (ℂ×Vec 2)}
    (oh:O∈𝓝 (Freeze15.center v))(uh:U∈𝓝 ((0:ℂ),imagCenter v)):
    ∃R:ℝ,0<R∧∀{t:ℂ},‖t‖≤R→∀x∈closedBall (planeCenter v) (9*R),
      vecClock (t,x)∈O ∧(t,pairVec x)∈U:=by
  let c:=planeCenter v
  let f(z:ClockPlane):ℂ×Vec 2:=(z.1,pairVec z.2)
  have cf:Continuous f:=continuous_fst.prodMk (pair_cont.comp continuous_snd)
  have h1:vecClock ⁻¹' O ∈𝓝 ((0:ℂ),c):=vecClock.continuous.continuousAt.preimage_mem_nhds (by rw [clock_center];exact oh)
  have h2:f ⁻¹' U∈𝓝 ((0:ℂ),c):=cf.continuousAt.preimage_mem_nhds (by change U∈𝓝 ((0:ℂ),pairVec (planeCenter v));rw [pairVec_center];exact uh)
  obtain ⟨d,dp,inc⟩:=Metric.mem_nhds_iff.mp (inter_mem h1 h2)
  refine ⟨d/10,by positivity,?_⟩;intro t ts x xm
  apply inc
  rw [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff]
  exact ⟨by linarith,lt_of_le_of_lt (show dist x c≤9*(d/10) from xm) (by linarith)⟩
theorem inner_balls {X:Type*}[PseudoMetricSpace X]{x c:X}{r R:ℝ}
    (inner:x∈closedBall c R)(rad:r≤R):
    closedBall x r⊆closedBall c (2*R):=by
  intro y hy;rw [mem_closedBall] at *;linarith [dist_triangle y x c]
end EAC.ResultI.Weighted15.Divisor16
end
