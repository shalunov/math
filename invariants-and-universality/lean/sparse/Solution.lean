module

public import PairedRootSolution
public import ValencyDiagonalStatement

@[expose] public section
universe u
namespace IU.Root

theorem valency_diagonal : ValencyDiagonalStatement.{u} := by
  refine ⟨?_,eventually_ordinary_one_of_valency_cover full_root_calculation,
    valencyCover_bounds_product full_root_calculation⟩
  intro κ hSing S hInf hBelow hIndex hbad
  have hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i :=
    fun d hd => let ⟨i,hi,hd,_⟩ := hbad d hd; ⟨i,hi,hd⟩
  obtain ⟨J,e,_,_⟩ := singularScales κ hSing S hInf hBelow hIndex hCof
  exact ⟨J,e,product_diagonal_on_cardinal_set κ hSing S hInf hbad J e⟩

#print axioms valency_diagonal
end IU.Root
