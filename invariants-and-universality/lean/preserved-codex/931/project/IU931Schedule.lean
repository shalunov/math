import IU931Reindex

/-! Index choices for simultaneous refinements in Grebík §7. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function

/-- Visit each row infinitely often, starting no earlier than its row number. -/
theorem exists_schedule : ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧ ∀ i, {n | k n = i}.Infinite := by
  refine ⟨fun n => (Nat.unpair n).1, Nat.unpair_left_le, fun i =>
    Set.infinite_of_forall_exists_gt fun a => ?_⟩
  exact ⟨Nat.pair i (a+1), congrArg Prod.fst (Nat.unpair_pair i (a+1)),
    Nat.right_le_pair i (a+1)⟩

/-- Choose the next two indices simultaneously. At step n, every level
through n is already fixed, including the level for the scheduled row. -/
theorem refine_schedule (k : ℕ → ℕ) (kle : ∀ n, k n ≤ n) (R : ℕ → ℕ → Prop)
    (rich : ∀ i a, ∃ n ≥ a, R i n) (f : ℕ → ℕ) (M : ℕ → ℕ → ℕ)
    (N : ℕ → ℕ → ℕ → ℕ) :
    ∃ (a l : ℕ → ℕ), StrictMono a ∧ StrictMono l ∧ (∀ n, M (a n) n ≤ l n) ∧
      (∀ n, f (l n + 1) + 1 ≤ l (n+1)) ∧
      (∀ n, N (a n) n (l (k n) + 1) < a (n+1)) ∧
      (∀ n, R (l (k n) + 1) (a (n+1)-1)) := by
  have step (n : ℕ) (v : ℕ × (ℕ → ℕ)) :
      ∃ w : ℕ × (ℕ → ℕ), (∀ j ≤ n, w.2 j = v.2 j) ∧
        v.1 < w.1 ∧ v.2 n < w.2 (n+1) ∧ M w.1 (n+1) ≤ w.2 (n+1) ∧
        f (v.2 n + 1) + 1 ≤ w.2 (n+1) ∧ N v.1 n (v.2 (k n) + 1) < w.1 ∧
        R (v.2 (k n) + 1) (w.1 - 1) := by
    obtain ⟨b, hb, hr⟩ := rich (v.2 (k n) + 1) (max v.1 (N v.1 n (v.2 (k n) + 1)))
    let m := max (v.2 n + 1) (max (M (b+1) (n+1)) (f (v.2 n + 1) + 1))
    refine ⟨(b+1, update v.2 (n+1) m), fun j hj => update_of_ne (Nat.ne_of_lt
      (Nat.lt_succ_of_le hj)) _ _, Nat.lt_succ_of_le ((le_max_left _ _).trans hb), ?_⟩
    simp only [update_self, Nat.add_sub_cancel]
    exact ⟨Nat.lt_of_succ_le (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _),
      Nat.lt_succ_of_le ((le_max_right _ _).trans hb), hr⟩
  choose next spec using step
  let state : ℕ → ℕ × (ℕ → ℕ) :=
    Nat.rec (motive := fun _ => ℕ × (ℕ → ℕ)) (0, fun _ => M 0 0) next
  let a := fun n => (state n).1
  let l := fun n => (state n).2 n
  have stable (j n : ℕ) (h : j ≤ n) : (state n).2 j = l j := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hj ih => exact ((spec n (state n)).1 j hj).trans ih
  have progress (n : ℕ) : a n < a (n+1) ∧ l n < l (n+1) ∧ M (a (n+1)) (n+1) ≤ l (n+1) ∧
      f (l n + 1) + 1 ≤ l (n+1) ∧ N (a n) n (l (k n) + 1) < a (n+1) ∧
      R (l (k n) + 1) (a (n+1)-1) := by
    rw [← stable (k n) n (kle n)]
    exact (spec n (state n)).2
  refine ⟨a, l, strictMono_nat_of_lt_succ fun n => (progress n).1,
    strictMono_nat_of_lt_succ fun n => (progress n).2.1, ?_,
    fun n => (progress n).2.2.2.1, fun n => (progress n).2.2.2.2.1,
    fun n => (progress n).2.2.2.2.2⟩
  rintro (_ | n)
  · exact le_rfl
  · exact (progress n).2.2.1

end InvariantsUniversality.ProductsAndOrbit931
