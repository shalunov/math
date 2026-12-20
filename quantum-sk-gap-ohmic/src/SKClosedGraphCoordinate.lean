module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section


noncomputable section
open Set
open scoped Topology

namespace SK.PhysicalRenewal.Mehl
variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine closed unbounded graph can be filled in through bounded
linear coordinate maps, once the statement is known on an actual dense
linear generating family. No pointwise or Hilbert-only density is silently
substituted for graph density: the map to both coordinates is bounded. -/
theorem closed_graph_of_dense_coordinate {A : E →ₗ.[ℝ] E} (hA : A.IsClosed)
    (V W : Q →L[ℝ] E) {I : Type*} (g : I→Q)
    (hDense : Dense ((Submodule.span ℝ (range g)) : Set Q))
    (hmatch : ∀ i, (V (g i),W (g i))∈A.graph) (x : Q) :
    ∃ y : A.domain, (y:E)=V x ∧ A y=W x := by
  let T := V.prod W
  let L : Submodule ℝ Q := A.graph.comap T.toLinearMap
  have hL : IsClosed (L : Set Q) := (show IsClosed (A.graph : Set (E×E)) from hA).preimage T.continuous
  have hle : Submodule.span ℝ (range g) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hmatch i
  have hs := closure_minimal (show ((Submodule.span ℝ (range g)) : Set Q) ⊆ L from hle) hL
  rw [hDense.closure_eq] at hs
  have hn : (V x,W x) ∈ A.graph := hs (mem_univ x)
  exact (LinearPMap.mem_graph_iff A).mp hn

#print axioms closed_graph_of_dense_coordinate
end SK.PhysicalRenewal.Mehl
