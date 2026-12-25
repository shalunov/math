import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace GH
open Finset
variable (r : ℕ) (x : ℕ → ℕ)

/-- State at j stores Nⱼ, Nⱼ₊₁, Aⱼ, Aⱼ₊₁. -/
def stage : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (26*r, 26*r+1, 4*r, 4*r)
  | j+1 =>
    let s := stage j
    let a := s.2.2.1
    let c := a + (4*a + (2*r + s.1*((Ico s.1 s.2.1).sup x + 1)))
    (s.2.1, max (s.2.1+1) (6*c+2*r), s.2.2.2, c)

def N (j : ℕ) := (stage r x j).1
def A (j : ℕ) := (stage r x j).2.2.1
def M (j : ℕ) := (Ico (N r x j) (N r x (j+1))).sup x
def B (j : ℕ) := 2*r + N r x j * (M r x j + 1)

theorem N_step (j : ℕ) :
    N r x (j+2) = max (N r x (j+1) + 1) (6*A r x (j+2) + 2*r) := rfl

theorem N_bound (j : ℕ) : 6*A r x j + 2*r ≤ N r x j := by
  match j with
  | 0 => change 6*(4*r)+2*r ≤ 26*r; omega
  | 1 => change 6*(4*r)+2*r ≤ 26*r+1; omega
  | j+2 => rw [N_step]; exact le_max_right _ _

theorem N_strict : StrictMono (N r x) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|j)
  · exact Nat.lt_succ_self (26*r)
  · rw [N_step]; omega

theorem block {n : ℕ} (h : 26*r ≤ n) :
    ∃ j, N r x j ≤ n ∧ n < N r x (j+1) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, le_rfl, Nat.lt_succ_self _⟩
  | succ n _ ih =>
    obtain ⟨j, hj, hk⟩ := ih
    by_cases e : n+1 < N r x (j+1)
    · exact ⟨j, by omega, e⟩
    · exact ⟨j+1, by omega, lt_of_le_of_lt hk (N_strict r x (Nat.lt_succ_self _))⟩

theorem le_M {j n : ℕ} (h : N r x j ≤ n) (k : n < N r x (j+1)) :
    x n ≤ M r x j := le_sup (f := x) (mem_Ico.mpr ⟨h,k⟩)

theorem M_attained (j : ℕ) :
    ∃ n, N r x j ≤ n ∧ n < N r x (j+1) ∧ M r x j = x n := by
  obtain ⟨n,h,e⟩ := exists_mem_eq_sup (Ico (N r x j) (N r x (j+1)))
    ⟨_, mem_Ico.mpr ⟨le_rfl, N_strict r x (Nat.lt_succ_self _)⟩⟩ x
  exact ⟨n, (mem_Ico.mp h).1, (mem_Ico.mp h).2, e⟩

theorem A_sum (j : ℕ) : A r x j = 4*r +
    ∑ i ∈ range j, if i%2 = j%2 then 4*A r x i + B r x i else 0 := by
  induction j using Nat.twoStepInduction with
  | zero => simp; rfl
  | one => simp; rfl
  | more j ih _ =>
    have eq : A r x (j+2) = A r x j + (4*A r x j + B r x j) := rfl
    rw [eq, sum_range_succ, sum_range_succ, show (j+2)%2 = j%2 by omega,
      ite_eq_right (show (j+1)%2 ≠ j%2 by omega), ite_eq_left rfl, add_zero, ← add_assoc (4*r), ← ih]

theorem stage_eq (j : ℕ) (y : ℕ → ℕ) (h : ∀ n < N r x j, x n = y n) :
    stage r x j = stage r y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih fun n hn => h n (hn.trans (N_strict r x (Nat.lt_succ_self _)))
    have m : (Ico (stage r x j).1 (stage r x j).2.1).sup x =
        (Ico (stage r x j).1 (stage r x j).2.1).sup y :=
      sup_congr rfl fun n hn => h n (mem_Ico.mp hn).2
    simp only [stage, ← e, m]

theorem measurable_local (f : (ℕ → ℕ) → ℕ)
    (h : ∀ x, ∃ m : ℕ, ∀ y, (∀ n < m, x n = y n) → f x = f y) : Measurable f := by
  intro s _
  have e : f ⁻¹' s = {x | ∃ m : ℕ, ∃ p : Fin m → ℕ,
      (∀ y : ℕ → ℕ, (∀ i : Fin m, y i = p i) → f y ∈ s) ∧ ∀ i : Fin m, x i = p i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := h x
      refine ⟨m, fun i => x i, fun y hy => ?_, fun _ => rfl⟩
      rw [← hm y (fun n hn => (hy ⟨n,hn⟩).symm)]
      exact hx
    · rintro ⟨m,p,hp,hx⟩
      exact hp x hx
  simp only [e, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => ?_
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

variable (j : ℕ)
theorem measurable_block (f : (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ) :
    Measurable (fun x => f (stage r x j) (M r x j)) := by
  apply measurable_local
  intro x
  refine ⟨N r x (j+1), fun y h => ?_⟩
  have e := stage_eq r x j y fun n hn => h n (hn.trans (N_strict r x (Nat.lt_succ_self _)))
  have m : M r x j = M r y j := by
    change (Ico (stage r x j).1 (stage r x j).2.1).sup x =
      (Ico (stage r y j).1 (stage r y j).2.1).sup y
    rw [← e]
    exact sup_congr rfl fun n hn => h n (mem_Ico.mp hn).2
  rw [e, m]

theorem measurable_N : Measurable (fun x => N r x j) := measurable_block r j fun s _ => s.1
theorem measurable_A : Measurable (fun x => A r x j) := measurable_block r j fun s _ => s.2.2.1
theorem measurable_M : Measurable (fun x => M r x j) := measurable_block r j fun _ m => m
theorem measurable_B : Measurable (fun x => B r x j) :=
  measurable_block r j fun s m => 2*r + s.1*(m+1)
end GH
