import IU1852OriginalBorelExactlyCountableM

open Set Function MeasureTheory
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

/-- The original orthogonal, with exactly the same underlying set. -/
def polar {N : Type u} (I : PrintedIdeal N) : PrintedIdeal N where
  carrier := orthogonal I.carrier
  finite_mem := by
    intro A h B _
    exact h.subset inter_subset_right
  subset_mem := by
    intro A B h hs
    exact orthogonal_subset_mem h hs
  union_mem := by
    intro A B ha hb C hc
    rw [inter_union_distrib_left]
    exact (ha C hc).union (hb C hc)

theorem polar_polar_carrier {N : Type u} {I : PrintedIdeal N} (h : IsFrechet I) :
    (polar (polar I)).carrier = I.carrier := h.symm

theorem polar_isFrechet {N : Type u} (I : PrintedIdeal N) :
    IsFrechet (polar I) := by
  apply Set.Subset.antisymm
  · intro A ha B hb
    rw [inter_comm]
    exact hb A ha
  · intro A ha B hb
    apply ha B
    intro C hc
    rw [inter_comm]
    exact hc B hb

#print axioms polar_polar_carrier
#print axioms polar_isFrechet

end InvariantsUniversality.Return.CountableSeparation
