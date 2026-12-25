import IU1853OneStep

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

variable {ι : Type}

/-- A monochromatic level matrix dominating the entire k-th level
of each cone rooted at r. The level L is shared by every coordinate. -/
def DenseLevelMatrix (c : (ι → BinNode) → Bool) (r : ι → BinNode) (k : ℕ) (b : Bool) : Prop :=
  ∃ L : ℕ, k ≤ L ∧ ∃ X : ι → Set BinNode,
    (∀ i, ∀ x ∈ X i, x.length = L ∧ r i <+: x) ∧
    (∀ i, ∀ y : BinNode, y.length = k → r i <+: y → ∃ x ∈ X i, y <+: x) ∧
    ∀ x : ι → BinNode, (∀ i,x i ∈ X i) → c x = b

theorem DenseLevelMatrix.mono {c : (ι → BinNode) → Bool} {r : ι → BinNode}
    {j k : ℕ} {b : Bool} (h : DenseLevelMatrix c r k b) (hj : j ≤ k) :
    DenseLevelMatrix c r j b := by
  obtain ⟨L,hL,X,hX,hd,hc⟩ := h
  refine ⟨L,hj.trans hL,X,hX,?_,hc⟩
  intro i y hy hp
  have he : (y ++ List.replicate (k-j) false).length = k := by
    rw [List.length_append,List.length_replicate,hy,Nat.add_sub_of_le hj]
  obtain ⟨x,hx,hp'⟩ := hd i _ he (hp.trans (List.prefix_append _ _))
  exact ⟨x,hx,(List.prefix_append _ _).trans hp'⟩

#print axioms DenseLevelMatrix.mono

end InvariantsUniversality.Return.CountableSeparation.Milliken
