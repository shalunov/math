import VTrials

/-! This particular explicit digit encoder cannot supply the persistent
first-level separation needed for the inverse obstruction. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


variable (T : Trees) (e : Tolerances) (n : ℕ)

theorem sparse_words (tw : Bool) :
    Sparse (name T e tw (n+1) (origin T n))
      (fun i : Fin (n+1) => name T e tw (n+1) (probe T n i)) := by
  let u := fun z => name T e tw n (old T e n (origin T n) z)
  let v := fun i z => name T e tw n (old T e n (probe T n i) z)
  have hh (z : Column T e n) : Sparse (u z) (fun i => v i z) := by
    refine ⟨fun i => (name_length _ _ _ _ _).trans (name_length _ _ _ _ _).symm,?_⟩
    intro p i j hi hj
    exact old_sparse T e n z i j
      (fun h => hi (by simp only [u,v,h])) (fun h => hj (by simp only [u,v,h]))
  cases tw with
  | false => exact Sparse.concatenate (u:=u) (v:=v) hh
  | true =>
    exact Sparse.decorated (a:=angle T e n) (n:=n) (l:=ell T e n)
      (c:=(frame T e n).grid.c.val) (u:=u) (v:=v) hh

theorem level_one : 1 ≤ rank T (n+1) :=
  (label_level T _ 1 (by decide)).mpr ⟨0,Nat.succ_pos _,History.first_length T⟩

theorem small_decoration :
    ∃ j k : Row T (n+1), π T (level_one T n) j ≠ π T (level_one T n) k ∧
      Spacer.fbar (name T e true (n+1) j) (name T e true (n+1) k) ≤ 1 / ((n+1 : ℕ) : ℝ) := by
  have hp : 0 < (name T e true (n+1) (origin T n)).length := by
    rw [name_length,decorated_length]
    exact (angle T e _).pos
  obtain ⟨i,hi⟩ := (sparse_words T e n true).small (Nat.succ_pos n) hp
  exact ⟨origin T n,probe T n i,distinct_level T n (level_one T n) i,hi⟩

theorem no_uniform_separation {α : ℝ} (ha : 0 < α) (N : ℕ) :
    ∃ n ≥ N, ∃ j k : Row T (n+1), π T (level_one T n) j ≠ π T (level_one T n) k ∧
      Spacer.fbar (name T e true (n+1) j) (name T e true (n+1) k) < α := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ha
  let n := max N m
  obtain ⟨j,k,hk,hf⟩ := small_decoration T e n
  refine ⟨n,le_max_left _ _,j,k,hk,lt_of_le_of_lt (hf.trans ?_) hm⟩
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  exact add_le_add_left (Nat.cast_le.mpr (le_max_right N m)) _

end ToralAbC.Nested.Variable
