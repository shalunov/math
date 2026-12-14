module

public import CutForms

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


lemma walk_comm (u v : V) (F : Family V) : walk u (walk v F) = walk v (walk u F) := by
  funext m x
  simp only [walk_eval, add_assoc]
  rw [add_comm v u, add_comm (-v) u, add_comm v (-u), add_comm (-v) (-u)]
  ring

lemma sweeps_walk (l : List V) (u : V) (F : Family V) :
    sweeps l (walk u F) = walk u (sweeps l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons v l h => rw [sweeps_cons, sweeps_cons, walk_comm v, h]

lemma sweeps_comm (l z : List V) (F : Family V) :
    sweeps l (sweeps z F) = sweeps z (sweeps l F) := by
  induction z generalizing F with
  | nil => rfl
  | cons v z h => rw [sweeps_cons, sweeps_cons, h, sweeps_walk]

lemma sweeps_app (l z : List V) (F : Family V) :
    sweeps (l++z) F = sweeps z (sweeps l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons v l h => rw [List.cons_append, sweeps_cons, sweeps_cons, h]

def reps (l : List V) : ℕ → List V
  | 0 => []
  | T+1 => l ++ reps l T

@[simp] lemma rep_step (l : List V) (T : ℕ) (F : Family V) :
    sweeps (reps l (T+1)) F = sweeps (reps l T) (sweeps l F) :=
  sweeps_app _ _ _

lemma rep_cons (l : List V) (u : V) (T : ℕ) (F : Family V) :
    sweeps (reps (u::l) T) F = sweeps (reps [u] T) (sweeps (reps l T) F) := by
  induction T generalizing F with
  | zero => rfl
  | succ T ih =>
    rw [rep_step, ih, rep_step [u], rep_step l, sweeps_cons, sweeps_cons, sweeps_nil,
        sweeps_walk l, sweeps_walk]

lemma sweeps_mono (l : List V) {F G : Family V} {m : ℕ} {c : ℝ}
    (h : ∀ x, F m x ≤ G m x + c) (x : V) :
    sweeps l F m x ≤ sweeps l G m x + c := by
  induction l generalizing F G with
  | nil => exact h x
  | cons u l ih =>
    rw [sweeps_cons, sweeps_cons]
    apply ih; intro x
    rw [walk_eval,walk_eval]
    linarith [h (x+u),h (x+ -u)]

lemma reps_mono {l z : List V} {F : Family V} {c : ℝ}
    (h : ∀ m x, sweeps z F m x ≤ sweeps l F m x + c) (T m : ℕ) (x : V) :
    sweeps (reps z T) F m x ≤ sweeps (reps l T) F m x + T*c := by
  induction T generalizing x with
  | zero => simp [reps]
  | succ T ih =>
    rw [rep_step, rep_step, Nat.cast_succ]
    have h₁ := sweeps_mono (reps z T) (h m) x
    rw [sweeps_comm _ l] at h₁
    have h₂ := sweeps_mono l ih x
    rw [sweeps_comm l (reps l T) F] at h₂
    linarith

end CutBridge
