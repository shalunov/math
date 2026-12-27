import VObstruction

/-! Which projected pairs collapse under an inherited even displacement?
Also test that none of the sparse probe pairs can be identified by any
first-level displacement. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


variable (T : Trees) (e : Tolerances) {n t d : ℕ}

theorem collapse_iff (hd : d ≤ t) (ht : t+1 ≤ rank T n) {g : Branch.Vector}
    (hg : present T n t g) (q : Q T ht) :
    lower T (Nat.succ_le_succ hd) ht (move T ht g q) =
      lower T (Nat.succ_le_succ hd) ht q ↔ rho d g = 0 := by
  rw [predecessor]
  exact ⟨free T _ (project_group hd hg) _,fun h => by rw [h,move_zero]⟩

theorem even_column_iff (hd : d ≤ t) (ht : t+1 ≤ rank T n) {g : Branch.Vector}
    (hg : present T n t g) (heven : parity g = 0)
    (j k : Row T (n+1))
    (he : π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g
      (π T (ht.trans (inc T n)) j)) (z : Column T e n) :
    π T ((Nat.succ_le_succ hd).trans ht) (old T e n k z) =
      π T ((Nat.succ_le_succ hd).trans ht) (old T e n j z) ↔ rho d g = 0 := by
  have h := skew_old T e ht hg j k he z
  rw [heven,toggle_zero] at h
  rw [← collapse_iff T hd ht hg (π T ht (old T e n j z)),← h,lower_row,lower_row]

theorem outside_orbit (n : ℕ) (i : Fin (n+1)) (g : Branch.Vector) :
    move T (level_one T n) g (π T (level_one T n) (origin T n)) ≠
      π T (level_one T n) (probe T n i) := by
  intro he
  have hv := congrArg (expose T (level_one T n)) he
  rw [move_view,expose_row,expose_row,origin,probe,apply_symm_apply,apply_symm_apply] at hv
  have hz := congrFun (congrFun hv ⟨0,by decide⟩) (spare n i)
  change 0 + sample T (n+1) (rho 0 g) (spare n i) = trial n _ i _ (spare n i) at hz
  simp [trial,sample,spare,show ¬ n+1+i.val ≤ n by omega] at hz

theorem small_outside_orbit (n : ℕ) :
    ∃ j k : Row T (n+1), π T (level_one T n) j ≠ π T (level_one T n) k ∧
      (∀ g, move T (level_one T n) g (π T (level_one T n) j) ≠ π T (level_one T n) k) ∧
      Spacer.fbar (name T e true (n+1) j) (name T e true (n+1) k) ≤ 1 / ((n+1 : ℕ) : ℝ) := by
  have hp : 0 < (name T e true (n+1) (origin T n)).length := by
    rw [name_length,decorated_length]
    exact (angle T e _).pos
  obtain ⟨i,hi⟩ := (sparse_words T e n true).small (Nat.succ_pos n) hp
  exact ⟨origin T n,probe T n i,distinct_level T n (level_one T n) i,outside_orbit T n i,hi⟩

end ToralAbC.Nested.Variable
