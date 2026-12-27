import FAAnchor

/-! The only visible index of a length-one history decodes to the root.
There are no positive-level coordinates in the visible subgroup. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Branch Saturation

theorem list_decode_zero : Encodable.decode (α := List ℕ) 0 = some [] :=
  Encodable.decode_list_zero

theorem node_zero : node 0 = [] := by
  rw [node, list_decode_zero]
  rfl

variable (w : Word Bits 1) (r : ℕ)

theorem seen_empty : Branch.seen w r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hu
  have h := (Finset.mem_filter.mp hi).2.2
  have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  rw [hi0, node_zero, List.length_nil] at h
  exact Nat.not_succ_le_zero r h

theorem support_empty (g : GroupAt w r) : g.val.support = ∅ := by
  have h : g.val.support ⊆ Branch.seen w r := g.property
  rw [seen_empty] at h
  exact Finset.subset_empty.mp h

theorem vector_zero (g : GroupAt w r) : g.val = (0 : List ℕ →₀ ZMod 2) :=
  Finsupp.support_eq_empty.mp (support_empty w r g)

theorem group_zero (g : GroupAt w r) : g = 0 := Subtype.ext (vector_zero w r g)

theorem translation_zero (g : GroupAt w r) : Branch.shift w r g = 0 := by
  rw [group_zero w r g, Branch.shift_zero]

theorem observed_bot : Saturation.observed w = ⊥ := by
  apply eq_bot_iff.mpr
  unfold Saturation.observed
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨n, g, rfl⟩
  rw [translation_zero]
  exact zero_mem _

theorem origin_eq_iff (x y : Cube 0) :
    Saturation.origin w x = Saturation.origin w y ↔ x = y := by
  have h := Saturation.coset w y (x - y)
  rw [sub_add_cancel, observed_bot, AddSubgroup.mem_bot, sub_eq_zero] at h
  exact h

end ToralAbC.Symbolic.DepthOne
