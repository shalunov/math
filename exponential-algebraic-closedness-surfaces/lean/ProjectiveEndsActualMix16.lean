module
public import ProjectiveEndsProjectors16
public import StrictBiChartLocus16
public import ProjectivePeakDegree15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Pivot15.Ends
open Weighted15 Weighted15.Block16 Weighted15.BiProjective16 StrictInitial
variable {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem choose_initial_pivot (h:InitialComponent V X):∃a:Fin n,∃x∈X,x a≠0:=by
  obtain ⟨f,dom⟩:=h.2.2.2.1
  refine ⟨f 0,?_⟩;by_contra! no
  exact one_ne_zero (dom (fun y=>y 0) (Poly.x 0) no (fun _=>1))
theorem additive_one_end (sf:Surface V):OneEnd (addClosure V):=by
  apply affine_one_end (addClosure V) (additive_prime sf.1.2.1) _ (additive_upper sf.2.2.2)
  obtain ⟨e,dom⟩:=sf.2.2.1
  exact ⟨e,fun f pf van y=>dom f pf (fun x hx=>van x.1 (fun _ _ h=>h x hx)) y⟩

theorem from_finite_escape (sf:Surface V)(B:Rows m n)(fd:DefRows W X B)
    (finite:(atInfinity (addClosure V) (graphPoint B)\slowInfinity n m).Nonempty):
    ∃p∈atInfinity (addClosure V) (graphPoint B),p∈Eslow n m ∧p∈closure (atInfinity (addClosure V) (graphPoint B)\Eslow n m):=by
  let i:Fin m:=⟨0,fd.1⟩
  obtain ⟨z,unit⟩:=fd.2.2.1 (fun _=>1)
  have ne:B i≠0:=by intro zero;have bad:=congrFun unit i;simp [addMap,lin,zero] at bad
  exact mixed_infinite_frontier (addClosure V) (additive_one_end sf) (graphPoint B) (graph_cont B) (compact_graph _ B) (slowInfinity n m)
    (slowInfinity_closed n m) (infinite_slow_point sf.1 B i ne) finite
end EAC.ResultI.Pivot15.Ends
end
