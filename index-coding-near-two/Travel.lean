module

public import Motion
public import Moments
public import Compare

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


lemma one_path (u : V) (T : ℕ) (F : Family V) (m : ℕ) (x : V) (z : ℤ) :
    sweeps (reps [u] T) F m (x + z • u) = run T (fun y => F m (x + y • u)) z := by
  induction T generalizing z with
  | zero => rfl
  | succ T ih =>
    rw [rep_step, sweeps_comm, sweeps_cons, sweeps_nil, walk_eval, run, ← ih, ← ih]
    rw [add_smul, sub_smul, one_smul, sub_eq_add_neg, ← add_assoc, ← add_assoc]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Gauge (F : Family V) (e : ι → V) (f : Finset ι → ℝ) : Prop :=
  (∀ m x A (z : ℤ), F m (x + z • disp e A) ≤ F m x + f A * |(z:ℝ)|) ∧
  (∀ m A (z : ℤ), F m (z • disp e A) = f A * |(z:ℝ)|)

lemma one_upper {F : Family V} {e : ι → V} {f : Finset ι → ℝ} (g : Gauge F e f)
    (A : Finset ι) (n T m : ℕ) (x : V) :
    sweeps (reps [n • disp e A] T) F m x ≤ F m x + n * f A * drift T := by
  have h (z : ℤ) : F m (x + z • (n • disp e A)) ≤ F m x + n * f A * |(z:ℝ)| := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    have hx := g.1 m x A (z*(n:ℤ))
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))] at hx
    linarith
  have p := one_path (n • disp e A) T F m x 0
  rw [zero_smul, add_zero] at p
  have hb := run_mono h T 0
  rw [run_add, run_const, run_mul] at hb
  rw [p]; exact hb

lemma one_equal {F : Family V} {e : ι → V} {f : Finset ι → ℝ} (g : Gauge F e f)
    (A : Finset ι) (n T m : ℕ) :
    sweeps (reps [n • disp e A] T) F m 0 = n * f A * drift T := by
  have he : (fun z : ℤ => F m (0 + z • (n • disp e A))) =
      (fun z : ℤ => n * f A * |(z:ℝ)|) := by
    funext z
    rw [zero_add, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, g.2, Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    ring
  have p := one_path (n • disp e A) T F m 0 0
  rw [zero_smul, add_zero, he, run_mul] at p
  exact p

theorem many_upper {F : Family V} {e : ι → V} {f : Finset ι → ℝ} (g : Gauge F e f)
    (l : List (Finset ι)) (n T m : ℕ) (x : V) :
    sweeps (reps (itinerary e n l) T) F m x ≤ F m x + n * (l.map f).sum * drift T := by
  induction l generalizing x with
  | nil =>
    have h : reps ([] : List V) T = [] := by
      induction T with
      | zero => rfl
      | succ T ih => rw [reps, List.nil_append, ih]
    simp [itinerary, h]
  | cons A l ih =>
    rw [show itinerary e n (A :: l) = n • disp e A :: itinerary e n l from rfl,
        rep_cons, List.map_cons, List.sum_cons]
    have h := sweeps_mono (reps [n • disp e A] T) ih x
    linarith [one_upper g A n T m x]

end CutBridge
