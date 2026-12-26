import CubeTrace
import Mathlib.Data.Nat.Nth

/-! Grebík §7. Enumerate the earlier occurrences of each row, and
connect consecutive finite-row replacements by literal one-bit changes. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Filter CubeTrace
open JPCube (Cantor)
open scoped Topology

def occurrence (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.count (fun m => k m = k n) n

theorem occurrence_card (k : ℕ → ℕ) (n : ℕ) :
    occurrence k n = ((Finset.range n).filter fun m => k m = k n).card :=
  Nat.count_eq_card_filter_range _ _

theorem occurrence_bijective {k : ℕ → ℕ} (hk : ∀ i, {n | k n = i}.Infinite) :
    Bijective (fun n => (k n, occurrence k n)) := by
  let locate (p : ℕ × ℕ) := Nat.nth (fun m => k m = p.1) p.2
  have undo : LeftInverse locate (fun n => (k n, occurrence k n)) :=
    fun n => Nat.nth_count (p := fun m => k m = k n) (n := n) rfl
  refine ⟨undo.injective, ?_⟩
  rintro ⟨i, j⟩
  let n := locate (i, j)
  have hn : k n = i := Nat.nth_mem_of_infinite (hk i) j
  refine ⟨n, Prod.ext hn ?_⟩
  change occurrence k n = j
  unfold occurrence
  rw [hn]
  exact Nat.count_nth_of_infinite (hk i) j

def readRows (k : ℕ → ℕ) (c : Grid) : Cantor :=
  fun n => c (k n) (occurrence k n)

theorem continuous_readRows (k : ℕ → ℕ) : Continuous (readRows k) :=
  continuous_pi fun n => (continuous_apply (occurrence k n)).comp (continuous_apply (k n))

theorem readRows_iff {k : ℕ → ℕ} (hk : ∀ i, {n | k n = i}.Infinite) (c d : Grid) :
    E3 c d ↔ ∀ i, {n | k n = i ∧ readRows k c n ≠ readRows k d n}.Finite := by
  refine forall_congr' fun i => ?_
  let D := {n | k n = i ∧ readRows k c n ≠ readRows k d n}
  have hi : InjOn (occurrence k) D := by
    intro m hm n hn e
    exact (occurrence_bijective hk).injective (Prod.ext (hm.1.trans hn.1.symm) e)
  have image : occurrence k '' D = {j | c i j ≠ d i j} := by
    ext j
    constructor
    · rintro ⟨n, ⟨hn, hne⟩, rfl⟩
      rw [← hn]
      exact hne
    · intro h
      obtain ⟨n, e⟩ := (occurrence_bijective hk).surjective (i, j)
      have hn : k n = i := congrArg Prod.fst e
      have ho : occurrence k n = j := congrArg Prod.snd e
      refine ⟨n, ⟨hn, ?_⟩, ho⟩
      rw [readRows, readRows, hn, ho]
      exact h
  change {j | c i j ≠ d i j}.Finite ↔ D.Finite
  rw [← image]
  exact finite_image_iff hi

/-- Replace exactly the rows below i. -/
def rowApprox (c d : Grid) (i : ℕ) : Grid :=
  fun j => if j < i then d j else c j

theorem rowApprox_zero (c d : Grid) : rowApprox c d 0 = c := by
  funext j
  simp [rowApprox]

theorem tendsto_rowApprox (c d : Grid) : Tendsto (rowApprox c d) atTop (𝓝 d) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
  exact (eventually_gt_atTop j).mono fun _ h => ite_eq_left h

/-- In the cylinder of the initial point x, fix all bits outside row i.
Within this set an edge changes precisely one bit of row i. -/
def rowEdge (k : ℕ → ℕ) (i : ℕ) (x a b : Cantor) : Prop :=
  (∀ m, k m ≠ i → a m = x m ∧ b m = x m) ∧
    ∃ n, k n = i ∧ a n ≠ b n ∧ ∀ m, m ≠ n → a m = b m

theorem rowEdge_prefix {k : ℕ → ℕ} {i : ℕ} {x a b : Cantor} (h : rowEdge k i x a b)
    {m : ℕ} (hm : m < Nat.nth (fun n => k n = i) 0) : a m = x m ∧ b m = x m := by
  apply h.1
  intro he
  rw [Nat.nth_zero] at hm
  exact hm.not_ge (Nat.sInf_le he)

/-- Traverse the differing bits in increasing order. No unchanged
coordinate is ever made into an edge. -/
theorem finite_row_chain {k : ℕ → ℕ} {i : ℕ} {x y : Cantor}
    (outside : ∀ m, k m ≠ i → x m = y m) (fin : {m | x m ≠ y m}.Finite) :
    Relation.ReflTransGen (rowEdge k i x) x y := by
  let p (n : ℕ) : Cantor := fun m => if m < n then y m else x m
  have keep (n m : ℕ) (h : k m ≠ i) : p n m = x m := by
    simp [p, outside m h]
  have path (n : ℕ) : Relation.ReflTransGen (rowEdge k i x) x (p n) := by
    induction n with
    | zero =>
      rw [show p 0 = x from funext fun m => ite_eq_right (Nat.not_lt_zero m)]
    | succ n ih =>
      have away (m : ℕ) (h : m ≠ n) : p n m = p (n+1) m := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · simp [p, hlt, Nat.lt_succ_of_lt hlt]
        · simp [p, Nat.not_lt.mpr hgt.le, Nat.not_lt.mpr hgt]
      by_cases he : x n = y n
      · have same : p n = p (n+1) := by
          funext m
          by_cases hm : m = n
          · subst m
            simp [p, he]
          · exact away m hm
        rwa [← same]
      · exact ih.tail ⟨fun m hm => ⟨keep n m hm, keep (n+1) m hm⟩,
          n, by_contra fun hn => he (outside n hn), by simpa [p] using he, away⟩
  obtain ⟨N, bound⟩ := fin.bddAbove
  have last : p (N + 1) = y := by
    funext m
    by_cases hm : m < N + 1
    · exact ite_eq_left hm
    · simp only [p, ite_eq_right hm]
      exact by_contra fun he => hm (Nat.lt_succ_of_le (bound he))
  rw [← last]
  exact path _

theorem rowApprox_chain {k : ℕ → ℕ} (hk : ∀ i, {n | k n = i}.Infinite)
    {c d : Grid} (h : E3 c d) (i : ℕ) :
    let x := readRows k (rowApprox c d i)
    let y := readRows k (rowApprox c d (i+1))
    Relation.ReflTransGen (rowEdge k i x) x y := by
  have away (m : ℕ) (hm : k m ≠ i) :
      readRows k (rowApprox c d i) m = readRows k (rowApprox c d (i+1)) m := by
    have iff : k m < i ↔ k m < i + 1 := by omega
    simp only [readRows, rowApprox, iff]
  apply finite_row_chain away
  apply ((readRows_iff hk c d).mp h i).subset
  intro m he
  have hm : k m = i := by_contra fun hn => he (away m hn)
  refine ⟨hm, ?_⟩
  change readRows k (rowApprox c d i) m ≠ readRows k (rowApprox c d (i+1)) m at he
  simpa [readRows, rowApprox, hm] using he

end InvariantsUniversality.ProductsAndOrbit931
