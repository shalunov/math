import IU1077WordPeak
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

def Clear (u : Word) (i : Fin 2) := ∀ (v : Word) (s : Bool), u ≠ v ++ [(i,s)]

theorem letter_mem (i : Fin 2) (s : Bool) : spell [(i,s)] ∈ Subgroup.zpowers (of i : F₂) := by
  cases s
  · exact inv_mem (Subgroup.mem_zpowers (of i : F₂))
  exact Subgroup.mem_zpowers _

theorem short_arm (w : Word) (h : IsReduced w) (i : Fin 2) :
    ∃ u : Word, IsReduced u ∧ Clear u i ∧
      (spell u)⁻¹*spell w ∈ Subgroup.zpowers (of i : F₂) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],IsReduced.nil,by simp [Clear],by rw [inv_mul_cancel]; exact one_mem _⟩
  | append_singleton l a ih =>
    obtain ⟨j,b⟩ := a
    by_cases t : j = i
    · subst j
      obtain ⟨u,r,c,k⟩ := ih (subleft h)
      refine ⟨u,r,c,?_⟩
      rw [spell_append,← mul_assoc]
      exact mul_mem k (letter_mem i b)
    refine ⟨_,h,?_,by rw [inv_mul_cancel]; exact one_mem _⟩
    intro v s e
    have := congrArg List.getLast? e
    simp at this
    exact t this.1

theorem clear_append {u : Word} {a : Fin 2 × Bool} (h : IsReduced u) (c : Clear u a.1)
    {v : Word} (k : IsReduced (a::v)) : IsReduced (u ++ a::v) := by
  cases u using List.reverseRecOn with
  | nil => exact k
  | append_singleton l b =>
    have ne : b.1 ≠ a.1 := by
      intro e
      exact c l b.2 (by rw [← e])
    have r : IsReduced ([b] ++ a::v) := isReduced_cons_cons.mpr ⟨fun e => (ne e).elim,k⟩
    exact IsReduced.append_overlap h r (by simp)

theorem inverse_block (a : Fin 2 × Bool) (n : ℕ) :
    invRev (replicate n a) = replicate n (a.1,!a.2) := by simp [invRev]

theorem arm_reduced {u : Word} {a : Fin 2 × Bool} (h : IsReduced u) (c : Clear u a.1)
    {n : ℕ} (hn : 0 < n) : IsReduced (u ++ replicate n a ++ invRev u) := by
  have l (x : Fin 2 × Bool) (e : x.1 = a.1) : IsReduced (u ++ replicate n x) := by
    have v := IsReduced.of_reduce_eq (reduce_replicate n x)
    cases n with
    | zero => omega
    | succ k =>
      rw [replicate_succ] at *
      exact clear_append h (e.symm ▸ c) v
  have t := inv_red (l (a.1,!a.2) rfl)
  rw [invRev_append,inverse_block,Bool.not_not] at t
  exact IsReduced.append_overlap (l a rfl) t (by simp [hn.ne'])

end
end IU1077.Graded.Cancellation
