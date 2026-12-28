import IU1077PowerBoundary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

theorem reduced_positive {w : Word} (h : ∀ x ∈ w, x.2 = true) : IsReduced w := by
  induction w with
  | nil => exact IsReduced.nil
  | cons a w ih =>
    cases w with
    | nil => exact IsReduced.of_reduce_eq (reduce_replicate 1 a)
    | cons b w =>
      exact isReduced_cons_cons.mpr
        ⟨fun _ => (h a mem_cons_self).trans (h b (by simp)).symm,
        ih fun c k => h c (mem_cons_of_mem _ k)⟩

theorem tape_read (k n : ℕ) :
    (spell (repeatWord (tape k) n)).toWord = repeatWord (tape k) n := by
  apply toWord_mk.trans
  apply IsReduced.reduce_eq
  apply reduced_positive
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    rw [repeatWord,forall_mem_append]
    refine ⟨ih,?_⟩
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rfl

theorem tape_nonzero (k n : ℕ) (hn : 0 < n) :
    spell (repeatWord (tape (20*k+1)) n) ≠ 1 := by
  intro h
  have e := congrArg (fun x : F₂ => x.toWord.length) h
  simp only [tape_read,repeated_length,tape_length,toWord_one,length_nil] at e
  exact (Nat.mul_pos hn (by omega)).ne' e

theorem repeat_letter (x : Fin 2 × Bool) (n : ℕ) : repeatWord [x] n = replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatWord,ih,replicate_add]
    rfl

end
end IU1077.Graded.Cancellation
