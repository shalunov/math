module
public import StrictOriginalSheetNeighborhood16
@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {n b:ℕ}{V:Set (Point n)}
theorem physical_logarithms (w:WeightedContact V)(C:Rows b n)(v:Vec 2)(vi:v∈w.O):
    ∃H>0,∃r>0,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→∀x∈ball v r,∀i,
       ‖lin (C i) (restored w t x)‖≤H*OldGrowth.scale w.b (t,x):=by
  obtain ⟨H,qp,src⟩:=size_of_rows w C w.b (fun i j _=>by unfold scaleWeights;split <;> first|exact w.gap.le|rfl) v vi
  obtain ⟨r,rp,bd⟩:=Metric.eventually_nhds_iff_ball.mp src
  exact ⟨H,qp,r,rp,fun t ht ne cap x hx=>bd (t,x) (by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ht,hx⟩) ne cap⟩
end EACJensen16.Raw16
end
