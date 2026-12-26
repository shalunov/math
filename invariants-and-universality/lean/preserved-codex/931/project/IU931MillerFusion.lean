import IU931MillerBlocks
import IU931MillerOpen
import IU931MillerStep

/-! The avoidance conclusion of Miller's Proposition 3.6 for E₃. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set CubeTrace

theorem miller_avoid (k : ℕ → ℕ) (hk : ∀ i, {n | k n = i}.Infinite)
    (R : Set (Grid × Grid))
    (me : ∀ (i : ℕ) (F : Set (ℕ × ℕ)), F.Finite →
      IsMeagre ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' R)) :
    ∃ P : Grid → Grid, Continuous P ∧ (∀ c d, E3 c d → E3 (P c) (P d)) ∧
      ∀ c d, ¬ E3 c d → (P c, P d) ∉ R := by
  classical
  obtain ⟨U, op, de, down, avoid⟩ := miller_open R me
  let A := {S : Set (ℕ × ℕ) // S.Finite}
  choose T t ft sub same step using
    fun (n : ℕ) (a : A) => miller_step U op de (k n) n a.val a.property
  let next (n : ℕ) (a : A) : A :=
    ⟨insert (Nat.unpair n) (T n a), (ft n a).insert _⟩
  let a : ℕ → A := Nat.rec ⟨∅, finite_empty⟩ next
  let S (n : ℕ) := (a n).val
  have inc (n : ℕ) : S (n+1) = insert (Nat.unpair n) (T n (a n)) := rfl
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    rw [inc]
    exact (sub n (a n)).trans (subset_insert _ _)
  obtain ⟨P, cp, hom, bound, block⟩ :=
    miller_blocks k hk S (fun n => (a n).property) mono (fun n => t n (a n))
      (fun n => same n (a n))
  refine ⟨P, cp, hom, ?_⟩
  intro c d ne
  let D (i : ℕ) := {n | k n = i ∧ readRows k c n ≠ readRows k d n}
  have bad : ∃ i, (D i).Infinite := not_forall.mp (fun h => ne ((readRows_iff hk c d).mpr h))
  let i := Nat.find bad
  have hi : (D i).Infinite := Nat.find_spec bad
  let F := {e : ℕ × ℕ | e.1 < i ∧ P c e.1 e.2 ≠ P d e.1 e.2}
  have hf : F.Finite := bound c d i fun j hj => not_not.mp (Nat.find_min bad hj)
  have hp : (P c, P d) ∈ fixedDifference i F := fun _ => Iff.rfl
  obtain ⟨N, hN⟩ := (hf.image Nat.pairEquiv).bddAbove
  apply avoid i F hf _ hp
  intro m
  obtain ⟨n, ⟨kn, diff⟩, large⟩ := hi.exists_gt (max N m)
  have subF : F ⊆ S n := by
    intro e he
    have lt : Nat.pairEquiv e < n := lt_of_le_of_lt (hN (mem_image_of_mem _ he))
      (lt_of_le_of_lt (le_max_left _ _) large)
    apply mono (Nat.succ_le_of_lt lt)
    rw [inc]
    exact mem_insert_iff.mpr (Or.inl (Nat.pairEquiv.symm_apply_apply e).symm)
  apply down i F hf m n (le_trans (le_max_right _ _) large.le) _ hp
  rw [← kn] at hp ⊢
  apply step n (a n) F subF _ hp (readRows k c n)
  intro r s hrs
  have mem : (r,s) ∈ S (n+1) \ S n :=
    ⟨by rw [inc]; exact mem_insert_of_mem _ hrs.1, hrs.2⟩
  have flip : readRows k d n = !(readRows k c n) := by
    revert diff
    cases readRows k c n <;> cases readRows k d n <;> decide
  exact ⟨block c n r s mem, (block d n r s mem).trans (congrArg (fun e => t n (a n) e r s) flip)⟩

end InvariantsUniversality.ProductsAndOrbit931
