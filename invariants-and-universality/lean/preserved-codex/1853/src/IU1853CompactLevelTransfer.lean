import IU1853ColourCompactness
import IU1853MatrixSelection

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Compactness in the proof of Theorem 3.2. A finite transversal
of a product of cones receives its limiting colors already at a
single level. Padding preserves every extension used in the test. -/
theorem compact_transfer {n : ℕ} (c : (Front n → BinNode) → Bool) :
    ∃ f : (Front n → BinNode) → Bool, ∀ (r : Front n → BinNode) (k : ℕ) (b : Bool),
      DominatingMatrix f r k b → DenseLevelMatrix c r k b := by
  obtain ⟨f,hf⟩ := compact_level_colouring c
  refine ⟨f,?_⟩
  intro r k b h
  obtain ⟨X,hfin,hx,hd,hmono⟩ := select_finite_matrix h
  obtain ⟨L,hL,hbound,hread⟩ := hf X hfin k
  refine ⟨L,hL,fun i => padLevel L '' X i,?_,?_,?_⟩
  · rintro i _ ⟨x,hi,rfl⟩
    exact ⟨padLevel_length (hbound i x hi),(hx i x hi).trans (padLevel_prefix L x)⟩
  · intro i y hy hr
    obtain ⟨x,hi,hp⟩ := hd i y hy hr
    exact ⟨padLevel L x,mem_image_of_mem _ hi,hp.trans (padLevel_prefix L x)⟩
  · intro z hz
    choose x hx' he using hz
    have eq : (fun i => padLevel L (x i)) = z := funext he
    rw [← eq,hread x hx']
    exact hmono x hx'

#print axioms compact_transfer

end InvariantsUniversality.Return.CountableSeparation.Milliken
