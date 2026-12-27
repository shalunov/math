import CHLanguage

/-! Same histories and exactly the offending pair of rows. Distinguish
the old decorated metric from the new chronological old-symbol metric. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances) (n : ℕ)

def sheet (w : Word Bits (n+1)) (j : Row T (n+1)) :=
  List.ofFn (fun z : Slot T e n =>
    rowLabel (s:=(H T e n).val) (d:=(W T e n).ratio.val)
      ((W T e n).instruction.perm w (slotAt T e n z,rowAt T e n j)))

theorem sheet_eq (w : Word Bits (n+1)) (j : Row T (n+1)) :
    sheet T e n w j = (bank T e n).line (code T (n+1) j) := by
  apply congrArg List.ofFn
  funext z
  apply (backRow T e n).injective
  exact read_perm T e n j z w

theorem strict_probe (w : Word Bits (n+1)) (i : Fin (n+1)) :
    1023/1024 ≤ fbar (sheet T e n w (origin T n)) (sheet T e n w (probe T n i)) := by
  rw [sheet_eq,sheet_eq]
  refine le_trans (b:=1-4/(radix n:ℝ)) ?_ ?_
  · have hr : (4096:ℝ) ≤ radix n := by exact_mod_cast big n
    rw [le_sub_comm,div_le_iff₀ (by linarith)]
    linarith
  · exact (bank T e n).test_rows T rfl i

theorem counterexample_test :
    ∃ i : Fin (n+1), π T (level_one T n) (origin T n) ≠ π T (level_one T n) (probe T n i) ∧
      (∀ g, move T (level_one T n) g (π T (level_one T n) (origin T n)) ≠
        π T (level_one T n) (probe T n i)) ∧
      fbar (Variable.name T e true (n+1) (origin T n))
        (Variable.name T e true (n+1) (probe T n i)) ≤ 1 / ((n+1 : ℕ) : ℝ) ∧
      ∀ w, 1023/1024 ≤ fbar (sheet T e n w (origin T n)) (sheet T e n w (probe T n i)) := by
  have hp : 0 < (Variable.name T e true (n+1) (origin T n)).length := by
    rw [Variable.name_length,Variable.decorated_length]
    exact (Variable.angle T e _).pos
  obtain ⟨i,hi⟩ := (sparse_words T e n true).small (Nat.succ_pos n) hp
  exact ⟨i,distinct_level T n (level_one T n) i,outside_orbit T n i,hi,fun w => strict_probe T e n w i⟩

end ToralAbC.Nested.Channel
