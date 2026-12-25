import IU1853StrongApproximation
import IU1853StrongTreeReader
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Powerset

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- All binary addresses at the next level of an n-level approximation. -/
abbrev Front (n : ℕ) := {x : BinNode // x.length = n}

instance frontFinite (n : ℕ) : Finite (Front n) :=
  List.finite_length_eq Bool n

theorem approx_finite (n : ℕ) (T : Tree) : (approx n T).Finite :=
  (List.finite_length_lt Bool n).image T.val

/-- Finitely many initial trees, of arbitrary heights, can be contained
in a given finite set of nodes. -/
theorem finite_approximations_inside {F : Set BinNode} (hf : F.Finite) :
    {a : Set BinNode | (∃ (n : ℕ) (T : Tree), a = approx n T) ∧ a ⊆ F}.Finite :=
  hf.powerset.subset fun _ h => h.2

theorem finite_approximations_inside_stem (n : ℕ) (T : Tree) :
    {a : Set BinNode | (∃ (m : ℕ) (S : Tree), a = approx m S) ∧ a ⊆ approx n T}.Finite :=
  finite_approximations_inside (approx_finite n T)

/-- A child of the other tree in the same cone must extend this
tree's child if it belongs to this tree. -/
theorem approx_child_prefix {S T : Tree} {x : BinNode} {i : Bool}
    (he : S.val x = T.val x) (h : T.val (x ++ [i]) ∈ range S.val) :
    S.val (x ++ [i]) <+: T.val (x ++ [i]) := by
  apply S.property.child_minimal ((strongTreeBits_true_iff _ _).2 h)
  rw [he]
  exact T.property.2.1 _ _ _ List.prefix_rfl

/-- The selected nodes determine their addresses. The root is minimal,
and each successive child is minimal in its prescribed cone. -/
theorem approx_eq_iff {n : ℕ} {S T : Tree} :
    approx n S = approx n T ↔ Agree n S T := by
  refine ⟨?_,Agree.approx_eq⟩
  intro he
  have hs (x : BinNode) (hx : x.length < n) : S.val x ∈ range T.val := by
    have hh : S.val x ∈ approx n T := he ▸ (show S.val x ∈ approx n S from ⟨x,hx,rfl⟩)
    exact image_subset_range _ _ hh
  have ht (x : BinNode) (hx : x.length < n) : T.val x ∈ range S.val := by
    have hh : T.val x ∈ approx n S := he.symm ▸ (show T.val x ∈ approx n T from ⟨x,hx,rfl⟩)
    exact image_subset_range _ _ hh
  intro x hx
  induction x using List.reverseRecOn with
  | nil =>
    obtain ⟨a,ha⟩ := hs [] hx
    obtain ⟨b,hb⟩ := ht [] hx
    have hp : S.val [] <+: T.val [] := hb ▸
      prefix_image_of_preservesDirections S.property.2.1 (List.nil_prefix (l := b))
    have hq : T.val [] <+: S.val [] := ha ▸
      prefix_image_of_preservesDirections T.property.2.1 (List.nil_prefix (l := a))
    exact hp.eq_of_length_le hq.length_le
  | append_singleton x i ih =>
    have h := ih ((List.prefix_append x [i]).length_le.trans_lt hx)
    exact (approx_child_prefix h (ht _ hx)).eq_of_length_le
      (approx_child_prefix h.symm (hs _ hx)).length_le

#print axioms frontFinite
#print axioms approx_finite
#print axioms finite_approximations_inside_stem
#print axioms approx_eq_iff

end InvariantsUniversality.Return.CountableSeparation.Milliken
