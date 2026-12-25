import IU1853UnsyncedMatrix

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Choose one representative above each eligible node of the finite
level. Every tuple of representatives still belongs to the given matrix. -/
theorem select_finite_matrix {n : ℕ} {c : (Front n → BinNode) → Bool}
    {r : Front n → BinNode} {k : ℕ} {b : Bool} (h : DominatingMatrix c r k b) :
    ∃ X : Front n → Set BinNode, (∀ i, (X i).Finite) ∧
      (∀ i, ∀ x ∈ X i, r i <+: x) ∧
      (∀ i, ∀ y : BinNode, y.length = k → r i <+: y → ∃ x ∈ X i, y <+: x) ∧
      ∀ x : Front n → BinNode, (∀ i, x i ∈ X i) → c x = b := by
  obtain ⟨Y,hd,hc⟩ := h
  let A (i : Front n) := {y : Front k // r i <+: y.val}
  have hrep (i : Front n) (y : A i) : ∃ x ∈ Y i, y.val.val <+: x :=
    hd i y.val.val y.val.property y.property
  choose f hf hp using hrep
  refine ⟨fun i => range (f i),fun i => finite_range (f i),?_,?_,?_⟩
  · rintro i _ ⟨y,rfl⟩
    exact y.property.trans (hp i y)
  · intro i y hy hr
    let z : A i := ⟨⟨y,hy⟩,hr⟩
    exact ⟨f i z,mem_range_self z,hp i z⟩
  · intro x hx
    apply hc
    intro i
    obtain ⟨z,hz⟩ := hx i
    exact hz ▸ hf i z

#print axioms select_finite_matrix

end InvariantsUniversality.Return.CountableSeparation.Milliken
