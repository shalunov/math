import IU634Inputs
import IU634Bank

/-! # Chapter 6, Lemma 6.3.4 — one stage of simultaneous thinning -/

namespace InvariantsUniversality.Chapter6.Thinning

noncomputable section
variable {D : Rows} {n : ℕ}

/-- The word before appending the bits which record the source.
The same cut is used for every branch and every active row. -/
def interim (D : Rows) (p : Stage n) (bank : (ℕ × Key n) → C) (x : Grid) (j i : ℕ) : Bool :=
  if j < p.cut ∧ i < p.cut then p.word x j i else bank (j,key D n j x) i

structure Batch (T : Schedule D) (p : Stage n) where
  m : ℕ
  bank : (ℕ × Key n) → C
  large : p.cut ≤ m
  active : n < m
  secure : ∀ l ≤ n, ∀ x, (T l).split n x →
    ∀ y, Box m ((T l).images (interim D p bank) x) y → y ∈ (T l).U

theorem batch_exists (T : Schedule D) (p : Stage n) : Nonempty (Batch T p) := by
  obtain ⟨m,b,hm,hb⟩ := finiteBank p.cut (demand T p)
  refine ⟨⟨max m (n+1),b,hm.trans (le_max_left ..),
    Nat.lt_of_succ_le (le_max_right ..),?_⟩⟩
  intro l hl x hx y hy
  let u := fun a => restrict n (x a)
  let z := fun a => fill (u a)
  have hz (a) : Agree (n+1) (z a) (x a) := fill_agree n (x a)
  have hs : (T l).split n z := by
    intro k hk
    obtain ⟨hle,hne⟩ := hx k hk
    refine ⟨hle,?_⟩
    rw [hz false k (by omega) n (by omega), hz true k (by omega) n (by omega)]
    exact hne
  let a : Jobs T n := ⟨(⟨l,by omega⟩,u),hs⟩
  apply hb a y
  intro s hj i hi
  change y s i = if s.val.1 < p.cut ∧ i < p.cut then p.word (z s.val.2) s.val.1 i
    else b (s.val.1,key D n s.val.1 (z s.val.2)) i
  rw [p.known (hz s.val.2).weaken, (hz s.val.2).key_eq D s.val.1]
  exact hy s (hj.trans_le (le_max_left ..)) i (hi.trans_le (le_max_left ..))

variable {T : Schedule D} {p : Stage n}

/-- At activation record the whole prefix. In older rows record the
current bit. Any padding outside the prescribed words uses zeros. -/
def Batch.write (w : Batch T p) (x : Grid) (j i : ℕ) : Bool :=
  if i < w.m then interim D p w.bank x j i
  else if j = n ∧ i ≤ w.m + n then x n (i - w.m)
  else if j < n ∧ i = w.m then x j n
  else false

def Batch.next (w : Batch T p) : Stage (n+1) where
  cut := w.m + n + 1
  bound := by omega
  word := w.write
  known := by
    intro x y h
    funext j i
    unfold Batch.write interim
    rw [p.known h.weaken, h.key_eq D j]
    by_cases hi : i < w.m
    · simp [hi]
    rw [ite_eq_right hi, ite_eq_right hi]
    by_cases ha : j = n ∧ i ≤ w.m + n
    · rw [ite_eq_left ha, ite_eq_left ha]
      exact h n (by omega) (i - w.m) (by omega)
    rw [ite_eq_right ha, ite_eq_right ha]
    by_cases ho : j < n ∧ i = w.m
    · rw [ite_eq_left ho, ite_eq_left ho]
      exact h j (by omega) n (by omega)
    simp [ho]

theorem Batch.grows (w : Batch T p) : p.cut < w.next.cut := by
  change p.cut < w.m + n + 1
  have := w.large
  omega

theorem Batch.preserves (w : Batch T p) (x : Grid) {j i : ℕ}
    (hj : j < p.cut) (hi : i < p.cut) : w.next.word x j i = p.word x j i := by
  simp [Batch.next, Batch.write, interim, hi.trans_le w.large, hj, hi]

theorem Batch.locality (w : Batch T p) {x y : Grid} {j : ℕ} (hj : j ∈ D j)
    (he : ∀ r ∈ D j, x r = y r) (hp : p.word x j = p.word y j) :
    w.next.word x j = w.next.word y j := by
  funext i
  change w.write x j i = w.write y j i
  unfold Batch.write interim
  rw [hp, key_local hj he, he j hj]
  by_cases h : j = n
  · subst j
    rw [he n hj]
  · simp [h]

/-- Once row j is active, matching current bits on D j suffice for the
new part of its word. Previously written bits need not match. -/
theorem Batch.tail (w : Batch T p) {x y : Grid} {j i : ℕ} (hj : j < n)
    (he : ∀ r ∈ D j, x r n = y r n) (hj' : j ∈ D j) (hi : p.cut ≤ i) :
    w.next.word x j i = w.next.word y j i := by
  simp [Batch.next, Batch.write, interim, Nat.not_lt.mpr hi, key_tail hj he,
    hj.ne, he j hj']

/-- Every active row records its own current bit at a fixed position
beyond the previous cut. -/
theorem Batch.record (w : Batch T p) {j : ℕ} (hj : j ≤ n) :
    ∃ i, p.cut ≤ i ∧ i < w.next.cut ∧ ∀ x, w.next.word x j i = x j n := by
  rcases hj.eq_or_lt with rfl | h
  · refine ⟨w.m + j, w.large.trans (Nat.le_add_right ..), Nat.lt_succ_self _, ?_⟩
    intro x
    simp [Batch.next, Batch.write, Nat.not_lt.mpr (Nat.le_add_right w.m j)]
  · refine ⟨w.m, w.large, Nat.lt_succ_of_le (Nat.le_add_right ..), ?_⟩
    intro x
    simp [Batch.next, Batch.write, h.ne, h]

theorem Batch.activation (w : Batch T p) {i : ℕ} (hi : i ≤ n) :
    ∃ k < w.next.cut, ∀ x, w.next.word x n k = x n i := by
  refine ⟨w.m + i, Nat.lt_succ_of_le (Nat.add_le_add_left hi _), ?_⟩
  intro x
  simp [Batch.next, Batch.write, Nat.not_lt.mpr (Nat.le_add_right w.m i), hi]

end
end InvariantsUniversality.Chapter6.Thinning
