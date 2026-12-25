import IU1853BinaryTypes
import IU1853BinaryRecursion
import Mathlib.Data.List.Induction

open Function

namespace InvariantsUniversality.Return.CountableSeparation

open BinaryNumbering

theorem sparse_index_child_lt (s : BinNode) (i : Bool) :
    index s < index (s ++ [i]) := by
  rw [index_child]
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem sparse_index_mono {s t : BinNode} (h : s <+: t) : index s ≤ index t := by
  obtain ⟨u,rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    rw [← List.append_assoc]
    exact ih.trans (sparse_index_child_lt _ _).le

/-- In the coordinates of the first complete tree, use level index(s)
for the node s. A passing digit is true only when forced by extension
through a right child of that level's selected node. -/
noncomputable def sparseNode (t : BinNode) : BinNode := by
  classical
  exact List.ofFn (fun i : Fin (index t) =>
    decide (∃ s : BinNode, index s = i.val ∧ s ++ [true] <+: t))

theorem sparseNode_length (t : BinNode) : (sparseNode t).length = index t :=
  List.length_ofFn

theorem sparseNode_digit {t : BinNode} {i : ℕ} (h : i < (sparseNode t).length) :
    (sparseNode t)[i] = true ↔ ∃ s : BinNode, index s = i ∧ s ++ [true] <+: t := by
  classical
  simp [sparseNode]

theorem sparseNode_prefix {s t : BinNode} (h : s <+: t) :
    sparseNode s <+: sparseNode t := by
  have hlen : (sparseNode s).length ≤ (sparseNode t).length := by
    rw [sparseNode_length,sparseNode_length]
    exact sparse_index_mono h
  refine List.prefix_iff_getElem.2 ⟨hlen,?_⟩
  intro i hi
  apply Bool.eq_iff_iff.2
  rw [sparseNode_digit hi, sparseNode_digit (hi.trans_le hlen)]
  constructor
  · rintro ⟨u,hu,hu'⟩
    exact ⟨u,hu,hu'.trans h⟩
  · rintro ⟨u,hu,hu'⟩
    have hl : u.length < s.length := by
      by_contra! hle
      have hp : s <+: u := List.prefix_of_prefix_length_le h
        ((List.prefix_append _ _).trans hu') hle
      rw [sparseNode_length] at hi
      exact (not_le_of_gt hi) ((sparse_index_mono hp).trans_eq hu)
    exact ⟨u,hu,List.prefix_of_prefix_length_le hu' h (by simp; omega)⟩

theorem sparseNode_passing_digit {s t : BinNode}
    (h : (sparseNode s).length < (sparseNode t).length) :
    (sparseNode t)[(sparseNode s).length] = true ↔ s ++ [true] <+: t := by
  rw [sparseNode_digit h]
  constructor
  · rintro ⟨u,hu,hu'⟩
    have he : u = s := index_injective (hu.trans (sparseNode_length s))
    exact he ▸ hu'
  · exact fun hs => ⟨s,(sparseNode_length s).symm,hs⟩

theorem sparseNode_directions : PreservesDirections sparseNode := by
  intro s t i h
  have hl : (sparseNode s).length < (sparseNode t).length := by
    rw [sparseNode_length,sparseNode_length]
    exact (sparse_index_child_lt s i).trans_le (sparse_index_mono h)
  have hbit : (sparseNode t)[(sparseNode s).length] = i := by
    cases i with
    | true => exact (sparseNode_passing_digit hl).2 h
    | false =>
      apply Bool.eq_false_of_not_eq_true
      intro he
      have ht := (sparseNode_passing_digit hl).1 he
      have heq := (List.prefix_of_prefix_length_le h ht (by simp)).eq_of_length (by simp)
      simp at heq
  have hp := sparseNode_prefix ((List.prefix_append _ _).trans h)
  have hi := List.take_prefix ((sparseNode s).length + 1) (sparseNode t)
  rw [List.take_succ_eq_append_getElem hl,hbit,← List.prefix_iff_eq_take.1 hp] at hi
  exact hi

/-- The secondary thinning of Avilés and Todorcevic, Theorem 4, in
binary coordinates. Every unrelated longer node passes on the left. -/
theorem exists_sparse_embedding :
    ∃ φ : BinNode → BinNode, Injective φ ∧ PreservesDirections φ ∧
      Injective (fun s => (φ s).length) ∧
      ∀ s t : BinNode, (φ s).length < (φ t).length → ¬ (φ s <+: φ t) →
        (φ t).take (φ s).length ++ [false] <+: φ t := by
  have hlen : Injective (fun s => (sparseNode s).length) := by
    intro s t h
    exact index_injective ((sparseNode_length s).symm.trans (h.trans (sparseNode_length t)))
  refine ⟨sparseNode,fun _ _ h => hlen (congrArg List.length h),sparseNode_directions,hlen,?_⟩
  intro s t hl hn
  have hbit : (sparseNode t)[(sparseNode s).length] = false := by
    apply Bool.eq_false_of_not_eq_true
    intro he
    exact hn (sparseNode_prefix ((List.prefix_append _ _).trans ((sparseNode_passing_digit hl).1 he)))
  have hi := List.take_prefix ((sparseNode s).length + 1) (sparseNode t)
  rw [List.take_succ_eq_append_getElem hl,hbit] at hi
  exact hi

#print axioms sparseNode_directions
#print axioms exists_sparse_embedding

end InvariantsUniversality.Return.CountableSeparation
