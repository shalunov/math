import IU11121Tree

/-! Uniform levels suffice in the front tests. This justifies using level
indices for the corresponding internal trees, independently of a model
transfer of the finite arithmetic. -/
open Set
namespace IU11121.Measured
noncomputable section
variable {d : Kind} (T : Tree d)

def level (n : ℕ) := {s ∈ T.nodes | s.length = n}

theorem level_front {n : ℕ} (h : T.root.length ≤ n) : Front T (level T n) n := by
  refine ⟨fun _ v => v.1,fun _ v => v.2.le,?_,?_⟩
  · rintro s ⟨_,hs⟩ t ⟨_,ht⟩ e
    exact e.eq_of_length (hs.trans ht.symm)
  · intro s hs m
    have u := List.take_prefix n s
    have r : T.root <+: s.take n := by
      obtain ⟨w,rfl⟩ := T.after _ hs
      rw [List.take_append,List.take_of_length_le h]
      exact List.prefix_append _ _
    exact ⟨_,⟨T.down s hs _ r u,by simp [min_eq_left m]⟩,u⟩

theorem norms_iff : Growing T ↔ ∀ n, ∃ N, ∀ s ∈ T.nodes, N ≤ s.length → n ≤ (T.creature s).n := by
  constructor
  · intro h n
    obtain ⟨A,N,c,f⟩ := h n
    refine ⟨N+1,?_⟩
    intro s hs ls
    obtain ⟨t,ht,u⟩ := c.2.2.2 s hs (Nat.le_of_succ_le ls)
    exact f t ht s hs u (fun e => by have l := c.2.1 t ht; rw [e] at l; omega)
  · intro h n
    obtain ⟨N,f⟩ := h n
    refine ⟨_,_,level_front T (le_max_right N T.root.length),?_⟩
    intro s hs t ht u _
    exact f _ ht ((le_max_left N T.root.length).trans (hs.2 ▸ u.length_le))

theorem empty_le_cut (A : Set (Node d)) (n : ℕ) (s : Node d) :
    cut T ∅ n s ≤ cut T A n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    conv => rhs; rw [cut]
    split
    · exact (cut_bounds _ _ _ _).2
    · rw [cut,ite_eq_right (notMem_empty _)]
      exact mono _ fun _ _ => ih _

theorem level_cut (L n : ℕ) (s : Node d) (h : s.length + n ≤ L) :
    cut T (level T L) n s = cut T ∅ n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hn : s ∉ level T L := fun m => by have l := m.2; omega
    rw [cut,ite_eq_right hn,cut,ite_eq_right (notMem_empty _)]
    have eq (w : Word d s.length) : cut T (level T L) n (next s w) =
        cut T ∅ n (next s w) := ih _ (by simp [next]; omega)
    simp only [eq]

theorem positive_iff : Positive T ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n, ε ≤ cut T ∅ n T.root := by
  constructor
  · rintro ⟨ε,h,f⟩
    refine ⟨ε,h,?_⟩
    intro n
    have b := f _ _ (level_front T (Nat.le_add_right T.root.length n))
    rwa [Nat.add_sub_cancel_left,level_cut T _ _ _ le_rfl] at b
  · rintro ⟨ε,h,f⟩
    exact ⟨ε,h,fun A _ _ => (f _).trans (empty_le_cut T A _ _)⟩

#print axioms positive_iff
end
end IU11121.Measured
