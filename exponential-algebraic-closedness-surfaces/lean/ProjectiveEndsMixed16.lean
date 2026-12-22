module
public import ProjectiveEndsBoundary16
public import WeightedCompactPole15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Pivot15.Ends
variable {n:ℕ} {X:Type} [TopologicalSpace X] [NormalSpace X]
theorem mixed_infinite_frontier (S:Set (Vec n))(one:OneEnd S)(j:Vec n→X)(cj:Continuous j)
    (comp:IsCompact (closure (j '' S)))(E:Set X)(ec:IsClosed E)
    (inf:(atInfinity S j∩E).Nonempty)(finite:(atInfinity S j\E).Nonempty):
    ∃p∈atInfinity S j,p∈E∧p∈closure (atInfinity S j\E):=by
  let H:=atInfinity S j
  have cv:H⊆E∪closure (H\E):=by intro x hx;by_cases e:x∈E;exact Or.inl e;exact Or.inr (subset_closure ⟨hx,e⟩)
  by_contra! none
  have empty:H∩(E∩closure (H\E))=∅:=Set.eq_empty_iff_forall_notMem.mpr fun p hp=>none p hp.1 hp.2.1 hp.2.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (connected_atInfinity S one j cj comp) E (closure (H\E)) ec isClosed_closure cv empty with h|h
  · obtain ⟨p,mem,np⟩:=finite;exact np (h mem)
  obtain ⟨p,mem,ep⟩:=inf
  exact none p mem ep (h mem)
end EAC.ResultI.Pivot15.Ends
end
