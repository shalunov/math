import IU1853SingleCombType

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- A tree is read by the bits of its actual selected nodes. -/
noncomputable def strongTreeBits (φ : BinNode → BinNode) (x : BinNode) : Bool := by
  classical
  exact decide (x ∈ range φ)

/-- Read the address in reverse order. Start at a minimal selected
node and at each step choose a minimal selected extension in the
prescribed cone. This relation is defined on all bit sets. -/
def strongRead (a : BinNode → Bool) : BinNode → BinNode → Prop
  | [], y => a y = true ∧ ∀ z : BinNode, z <+: y → z ≠ y → a z ≠ true
  | i :: w, y => a y = true ∧ ∃ p : BinNode, strongRead a w p ∧ p ++ [i] <+: y ∧
      ∀ z : BinNode, p ++ [i] <+: z → z <+: y → z ≠ y → a z ≠ true

theorem strongTreeBits_true_iff (φ : BinNode → BinNode) (x : BinNode) :
    strongTreeBits φ x = true ↔ x ∈ range φ := by
  classical
  simp [strongTreeBits]

/-- Compare a selected node in a cone with the image of the opposite
child. Their fork recovers the parent and hence the original cone. -/
theorem StrongBinary.pullback_direction {φ : BinNode → BinNode} (hφ : StrongBinary φ)
    {p t : BinNode} {i : Bool} (h : φ p ++ [i] <+: φ t) : p ++ [i] <+: t := by
  cases i with
  | false =>
    obtain ⟨q,he,hq,_⟩ :=
      fork_pullback hφ.2.1 h (hφ.2.1 p (p ++ [true]) true List.prefix_rfl)
    exact hφ.1 he ▸ hq
  | true =>
    obtain ⟨q,he,_,hq⟩ :=
      fork_pullback hφ.2.1 (hφ.2.1 p (p ++ [false]) false List.prefix_rfl) h
    exact hφ.1 he ▸ hq

theorem StrongBinary.child_minimal {φ : BinNode → BinNode} (hφ : StrongBinary φ)
    {p z : BinNode} {i : Bool} (hz : strongTreeBits φ z = true)
    (h : φ p ++ [i] <+: z) : φ (p ++ [i]) <+: z := by
  obtain ⟨t,rfl⟩ := (strongTreeBits_true_iff φ z).1 hz
  exact prefix_image_of_preservesDirections hφ.2.1 (hφ.pullback_direction h)

/-- A strong tree determines its embedding, including every node
of the fixed comb, solely from its subset of the ambient tree. -/
theorem strongRead_iff {φ : BinNode → BinNode} (hφ : StrongBinary φ) (w y : BinNode) :
    strongRead (strongTreeBits φ) w y ↔ φ w.reverse = y := by
  have hmem (x : BinNode) : strongTreeBits φ (φ x) = true :=
    (strongTreeBits_true_iff φ _).2 (mem_range_self x)
  induction w generalizing y with
  | nil =>
    rw [strongRead,List.reverse_nil]
    constructor
    · rintro ⟨hy,hmin⟩
      obtain ⟨t,rfl⟩ := (strongTreeBits_true_iff φ y).1 hy
      by_contra h
      exact hmin (φ []) (prefix_image_of_preservesDirections hφ.2.1 List.nil_prefix) h (hmem [])
    · rintro rfl
      refine ⟨hmem [],?_⟩
      intro z hz hn hm
      obtain ⟨t,rfl⟩ := (strongTreeBits_true_iff φ z).1 hm
      exact hn (hz.eq_of_length_le
        (prefix_image_of_preservesDirections hφ.2.1 (List.nil_prefix (l := t))).length_le)
  | cons i w ih =>
    rw [strongRead,List.reverse_cons]
    have hchild := hφ.2.1 w.reverse (w.reverse ++ [i]) i List.prefix_rfl
    constructor
    · rintro ⟨hy,p,hp,hyc,hmin⟩
      obtain rfl := (ih p).1 hp
      by_contra hn
      exact hmin _ hchild (hφ.child_minimal hy hyc) hn (hmem _)
    · rintro rfl
      refine ⟨hmem _,φ w.reverse,(ih _).2 rfl,hchild,?_⟩
      intro z hzc hz hn hm
      exact hn (hz.eq_of_length_le (hφ.child_minimal hm hzc).length_le)

#print axioms StrongBinary.pullback_direction
#print axioms StrongBinary.child_minimal
#print axioms strongRead_iff

end InvariantsUniversality.Return.CountableSeparation
