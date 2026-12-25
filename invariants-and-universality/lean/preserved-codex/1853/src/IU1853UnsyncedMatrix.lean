import IU1853AnalyticMatrixObstruction

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- No synchronization among the selected nodes. Every cone
at the indicated depth has a representative in the factor. -/
def DominatingMatrix {ι : Type} (c : (ι → BinNode) → Bool)
    (r : ι → BinNode) (k : ℕ) (b : Bool) : Prop :=
  ∃ X : ι → Set BinNode,
    (∀ i, ∀ y : BinNode, y.length = k → r i <+: y → ∃ x ∈ X i, y <+: x) ∧
    ∀ x : ι → BinNode, (∀ i,x i ∈ X i) → c x = b

def padLevel (k : ℕ) (x : BinNode) : BinNode :=
  x ++ List.replicate (k - x.length) false

theorem padLevel_prefix (k : ℕ) (x : BinNode) : x <+: padLevel k x := List.prefix_append _ _

theorem padLevel_length {k : ℕ} {x : BinNode} (hx : x.length ≤ k) :
    (padLevel k x).length = k := by
  rw [padLevel,List.length_append,List.length_replicate,Nat.add_sub_of_le hx]

#print axioms padLevel_prefix
#print axioms padLevel_length

end InvariantsUniversality.Return.CountableSeparation.Milliken
