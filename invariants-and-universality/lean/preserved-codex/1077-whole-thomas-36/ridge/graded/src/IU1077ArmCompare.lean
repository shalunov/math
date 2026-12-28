import IU1077WordArm
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

theorem start_block {u : Word} {a : Fin 2 × Bool} {n r : ℕ} (h : r ≤ n) :
    u ++ replicate r a <+: u ++ replicate n a ++ invRev u := by
  apply prefix_append_of_prefix
  rw [prefix_append_right_inj]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [replicate_add]
  exact prefix_append ..

theorem arm_compare {u v : Word} {a b : Fin 2 × Bool} {n r : ℕ} (hn : 0 < n)
    (le : v.length ≤ u.length) (clear : Clear u a.1)
    (p : v ++ replicate r b <+: u ++ replicate n a ++ invRev u) :
    (v ++ replicate r b <+: u) ∨ (u = v ∧ a = b) := by
  by_cases l : (v ++ replicate r b).length ≤ u.length
  · exact Or.inl (prefix_of_prefix_length_le p (prefix_append_of_prefix (prefix_append ..)) l)
  right
  have i : u ++ [a] <+: v ++ replicate r b := by
    apply prefix_of_prefix_length_le (start_block (r := 1) hn) p
    simpa only [length_append,length_replicate] using Nat.succ_le_of_lt (Nat.lt_of_not_ge l)
  have vu : v <+: u ++ [a] := prefix_of_prefix_length_le (prefix_append ..) i
    (le.trans (by simp))
  have vu' := prefix_of_prefix_length_le vu (prefix_append u [a]) le
  obtain ⟨w,rfl⟩ := vu'
  rw [List.append_assoc,prefix_append_right_inj] at i
  have ab : a = b := by
    have t : a ∈ replicate r b := i.subset (show a ∈ w ++ [a] by simp)
    exact eq_of_mem_replicate t
  subst a
  have z : w = [] := by
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton s d =>
      have t : d ∈ replicate r b := i.subset (show d ∈ s ++ [d] ++ [b] by simp)
      have := eq_of_mem_replicate t
      subst d
      exact (clear (v ++ s) b.2 (by simp)).elim
  exact ⟨by rw [z,append_nil],rfl⟩

end
end IU1077.Graded.Cancellation
