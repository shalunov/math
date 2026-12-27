import BRBank

/-! Select exactly the complete old occurrences in an interval. The first
and last partial occurrences cost strictly fewer than two old words. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {I B : Type} {L : ℕ}

def jump (L o : ℕ) := if o % L = 0 then o / L else o / L + 1
def skip (L o : ℕ) := jump L o * L - o
def full (L o t : ℕ) := (t - skip L o) / L
def trim (xs : List I) (L o t : ℕ) := crop xs (jump L o) (full L o t)

theorem alignment (hL : 0 < L) (o : ℕ) :
    o + skip L o = jump L o * L ∧ skip L o < L := by
  have hm := Nat.mod_lt o hL
  have hd := Nat.div_add_mod o L
  rw [Nat.mul_comm] at hd
  unfold skip jump
  split
  · omega
  · rw [Nat.succ_mul]
    omega

theorem full_bounds (hL : 0 < L) (o t : ℕ) :
    full L o t * L ≤ t - skip L o ∧ t - full L o t * L < 2 * L := by
  have ha := (alignment hL o).2
  have hb := Nat.lt_mul_div_succ (t - skip L o) hL
  rw [Nat.mul_comm, Nat.succ_mul] at hb
  unfold full
  exact ⟨Nat.div_mul_le_self _ _, by omega⟩

theorem trim_sub (xs : List I) (L o t : ℕ) : (trim xs L o t).Sublist xs :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- An occurrence belongs to the numeric interval selected by trim
exactly when its whole half-open block is inside the crop. -/
theorem trim_iff (hL : 0 < L) (o t i : ℕ) :
    (jump L o ≤ i ∧ i < jump L o + full L o t) ↔
      o ≤ i * L ∧ i * L + L ≤ o + t := by
  have ha := alignment hL o
  have hf := (full_bounds hL o t).1
  have ht := Nat.lt_mul_div_succ (t - skip L o) hL
  rw [Nat.mul_comm, Nat.succ_mul] at ht
  change t - skip L o < full L o t * L + L at ht
  have mj : jump L o ≤ i ↔ jump L o * L ≤ i * L := (Nat.mul_le_mul_right_iff hL).symm
  have mi : i < jump L o + full L o t ↔
      i * L < (jump L o + full L o t) * L := by rw [← not_le, ← not_le (a := _ * L), Nat.mul_le_mul_right_iff hL]
  have pred (h : i < jump L o) : i * L + L ≤ jump L o * L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  have succ (h : i < jump L o + full L o t) :
      i * L + L ≤ jump L o * L + full L o t * L := by
    rw [← Nat.succ_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at mi
  constructor
  · rintro ⟨h, h'⟩
    have := mj.mp h
    have := succ h'
    omega
  · intro h
    have hx : jump L o ≤ i := by
      by_contra! hlt
      have := pred hlt
      omega
    exact ⟨hx,mi.mpr (by omega)⟩

theorem run_trim (X : Bank I B L) (hL : 0 < L) (xs : List I) (o t : ℕ) :
    X.run (trim xs L o t) = crop (crop (X.run xs) o t) (skip L o) (full L o t * L) := by
  unfold trim crop
  rw [← X.take, ← X.drop, List.drop_take, List.drop_drop, (alignment hL o).1,
    List.take_take, min_eq_left (full_bounds hL o t).1]

theorem trim_cost (X : Bank I B L) (hL : 0 < L) (xs : List I) {o t : ℕ}
    (h : o + t ≤ (X.run xs).length) :
    (X.run (trim xs L o t)).Sublist (crop (X.run xs) o t) ∧
    (X.run (trim xs L o t)).length = full L o t * L ∧
    t - (X.run (trim xs L o t)).length < 2 * L := by
  rw [run_trim X hL]
  refine ⟨(List.take_sublist _ _).trans (List.drop_sublist _ _), ?_⟩
  rw [crop_length, crop_exact h, min_eq_left (full_bounds hL o t).1]
  exact ⟨rfl, (full_bounds hL o t).2⟩
end ToralAbC.Symbolic.Replacement
