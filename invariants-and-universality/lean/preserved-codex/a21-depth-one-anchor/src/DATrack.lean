import BRNames
import NTNMatch

/-! A stream of absolute positions in a half-open interval. Taking floors
uses the physical origin, before renumbering for the finite grid. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

structure Track (k T : ℕ) where
  x : Fin k → ℕ
  inc : StrictMono x
  base : ℕ
  lo : ∀ i, base ≤ x i
  hi : ∀ i, x i < base + T

variable {k T U L : ℕ}

theorem floor_bounds (h : 0 < L) (x : ℕ) : x / L * L ≤ x ∧ x < x / L * L + L := by
  have ht := Nat.lt_mul_div_succ x h
  rw [Nat.mul_comm, Nat.succ_mul] at ht
  exact ⟨Nat.div_mul_le_self x L, ht⟩

theorem floor_cover (h : 0 < L) {x b : ℕ} (hx : x < b + T) :
    x / L < b / L + (T / L + 2) := by
  rw [Nat.div_lt_iff_lt_mul h, Nat.add_mul, Nat.add_mul]
  have ha := floor_bounds h b
  have ht := floor_bounds h T
  omega

namespace Track
variable (X : Track k T)

def localIndex : Fin k ↪o Fin T :=
  OrderEmbedding.ofStrictMono (fun i => ⟨X.x i - X.base, by have := X.hi i; have := X.lo i; omega⟩)
    (by
      intro i j hij
      have := X.inc hij
      have := X.lo i
      apply Fin.lt_def.mpr
      dsimp
      omega)

theorem local_val (i) : (X.localIndex i).val = X.x i - X.base := rfl

def bin (h : 0 < L) (i : Fin k) : Fin (T / L + 2) :=
  ⟨X.x i / L - X.base / L, by have := floor_cover h (X.hi i); have hh := Nat.div_le_div_right (c := L) (X.lo i); omega⟩

theorem bin_mono (h : 0 < L) : Monotone (X.bin h) := by
  intro i j hij
  exact Nat.sub_le_sub_right (Nat.div_le_div_right (X.inc.monotone hij)) _

theorem unbin (h : 0 < L) (i : Fin k) :
    X.base / L + (X.bin h i).val = X.x i / L :=
  Nat.add_sub_of_le (Nat.div_le_div_right (X.lo i))

theorem bin_capacity (h : 0 < L) (s : Finset (Fin k)) (j : Fin (T / L + 2))
    (hj : ∀ i ∈ s, X.bin h i = j) : s.card ≤ L := by
  let b := (X.base / L + j.val) * L
  have bound (i) (hi : i ∈ s) : b ≤ X.x i ∧ X.x i < b + L := by
    have hx := floor_bounds h (X.x i)
    rwa [← X.unbin h i, hj i hi] at hx
  have hc : s.card ≤ (range L).card := by
    apply card_le_card_of_injOn (fun i => X.x i - b)
    · intro i hi
      have := bound i hi
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj' he
      have := bound i hi
      have := bound j hj'
      dsimp at he
      exact X.inc.injective (by omega)
  simpa using hc

def grid (Y : Track k U) (h : 0 < L) : Replacement.Grid k (T/L+2) (U/L+2) :=
  ⟨X.bin h, Y.bin h, X.bin_mono h, Y.bin_mono h⟩

def floorStream {m : ℕ} (h : 0 < L) (f : Fin m → Fin k)
    (hf : StrictMono (fun i => X.bin h (f i))) : Track m (T/L+2) where
  x i := X.x (f i) / L
  inc := by
    intro i j hij
    have hi : (X.bin h (f i)).val < (X.bin h (f j)).val := hf hij
    dsimp only
    rw [← X.unbin h, ← X.unbin h (f j)]
    exact Nat.add_lt_add_left hi _
  base := X.base / L
  lo i := Nat.div_le_div_right (X.lo (f i))
  hi i := floor_cover h (X.hi (f i))

end Track
end ToralAbC.Symbolic.DepthOne
