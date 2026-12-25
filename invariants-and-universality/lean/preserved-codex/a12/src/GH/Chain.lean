import GH.Normal
import GH.Blocks

namespace GH
variable {X : Type*} (G : SimpleGraph X) [G.LocallyFinite] (K : Exhaust G)
  (r : ℕ) (x : ℕ → ℕ) (j : ℕ)

def V : Set X := {v | ∃ n, N r x j ≤ n ∧ n < N r x (j+1) ∧ a G K v n ≤ x n}
def W : Set X := thick G r (V G K r x j)

theorem V_ball {v w : X} (h : v ∈ V G K r x j) (d : Near G (N r x j) v w) :
    E K (M r x j) v w := by
  obtain ⟨n,l,u,p⟩ := h
  exact (a_le G K v n _).mp (p.trans (le_M r x l u)) w (near_mono d l)

/-- Count each centre once. Revisiting it consumes no additional step. -/
theorem centers {v w : X} (h : F G (N r x j) (V G K r x j) v w) :
    ∃ s ⊆ {z | E K (M r x j) v z}, w ∈ s ∧
      ∀ z ∈ s, Near G (N r x j * (s.ncard - 1)) v z := by
  induction h with
  | start =>
    exact ⟨{v}, Set.singleton_subset_iff.mpr ((E_eqv K _).refl v), rfl,
      by rintro z (rfl : z = v); exact near_self _ _ _⟩
  | @step w u p d _ ih =>
    obtain ⟨s,sub,hw,b⟩ := ih
    by_cases e : u ∈ s
    · exact ⟨s,sub,e,b⟩
    have fin := (E_fin K _ v).subset sub
    have pos := (Set.ncard_pos fin).mpr ⟨w,hw⟩
    have edge := V_ball G K r x j p.right d
    refine ⟨insert u s, Set.insert_subset ((E_eqv K _).trans (sub hw) edge) sub,
      Set.mem_insert _ _, ?_⟩
    rw [Set.ncard_insert_of_notMem e fin, Nat.add_sub_cancel]
    rintro z (rfl | hz)
    · have a := near_add (b w hw) d
      rwa [← Nat.mul_succ, show (s.ncard - 1).succ = s.ncard by omega] at a
    · exact near_mono (b z hz) (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem V_bound : Bound G (N r x j) (V G K r x j) (N r x j * M r x j) := by
  intro v w h
  obtain ⟨s,sub,hw,b⟩ := centers G K r x j h
  have m := (Set.ncard_le_ncard sub (E_fin K _ v)).trans (E_card K _ v)
  exact near_mono (b w hw) (Nat.mul_le_mul_left _ (by omega))

theorem W_bound : Bound G (6 * A r x j) (W G K r x j) (B r x j) := by
  intro v w h
  have n := N_bound r x j
  have d := thick_bound (V_bound G K r x j) (t := r) (n := 6 * A r x j) (by omega) h
  exact near_mono d (by unfold B; rw [Nat.mul_succ]; omega)
end GH
