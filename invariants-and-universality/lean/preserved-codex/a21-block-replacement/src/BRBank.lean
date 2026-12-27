import FSNames

/-! Concatenating the supplied old words in occurrence order. The occurrence
type, preword labels and physical alphabet can be different types. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {A B I J : Type} {L R : ℕ}

structure Bank (I B : Type) (L : ℕ) where
  word : I → List B
  size : ∀ i, (word i).length = L

namespace Bank
variable (X : Bank I B L)

def run (xs : List I) := (xs.map X.word).flatten

theorem cons (i : I) (xs : List I) : X.run (i :: xs) = X.word i ++ X.run xs := rfl
theorem append (xs ys : List I) : X.run (xs ++ ys) = X.run xs ++ X.run ys := by
  rw [run, List.map_append, List.flatten_append]; rfl

theorem length (xs : List I) : (X.run xs).length = xs.length * L := by
  induction xs with
  | nil => simp [run]
  | cons i xs ih =>
    rw [X.cons, List.length_append, X.size, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem drop (xs : List I) (i : ℕ) :
    (X.run xs).drop (i * L) = X.run (xs.drop i) := by
  by_cases h : i ≤ xs.length
  · have he := X.append (xs.take i) (xs.drop i)
    rw [List.take_append_drop] at he
    rw [he, List.drop_append, List.drop_eq_nil_of_le (by rw [X.length, List.length_take, min_eq_left h]),
      X.length, List.length_take, min_eq_left h, Nat.sub_self, List.drop_zero, List.nil_append]
  · rw [List.drop_eq_nil_of_le (by rw [X.length]; exact Nat.mul_le_mul_right _ (by omega)),
      List.drop_eq_nil_of_le (by omega)]
    rfl

theorem take (xs : List I) (i : ℕ) :
    (X.run xs).take (i * L) = X.run (xs.take i) := by
  have h := List.take_append_drop (i * L) (X.run xs)
  rw [X.drop] at h
  exact List.append_cancel_right (h.trans (by rw [← X.append, List.take_append_drop]))

theorem one (xs : List I) (i : Fin xs.length) :
    crop (X.run xs) (i.val * L) L = X.word (xs.get i) := by
  rw [crop, X.drop, List.drop_eq_getElem_cons i.isLt, X.cons,
    List.take_append_of_le_length (by rw [X.size]), List.take_of_length_le (by rw [X.size])]
  rfl

variable {xs : List I}

def index (hL : 0 < L) (xs : List I) (p : Fin (X.run xs).length) : Fin xs.length :=
  ⟨p.val / L, (Nat.div_lt_iff_lt_mul hL).mpr (p.isLt.trans_eq (X.length xs))⟩

theorem index_mono (hL : 0 < L) (xs : List I) : Monotone (X.index hL xs) :=
  fun _ _ h => Nat.div_le_div_right h

theorem interval (hL : 0 < L) {p : Fin (X.run xs).length} {i : Fin xs.length}
    (hp : X.index hL xs p = i) :
    i.val * L ≤ p.val ∧ p.val < i.val * L + L := by
  subst i
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  change p.val < p.val / L * L + L
  have h := Nat.lt_mul_div_succ p.val hL
  rwa [Nat.mul_comm, Nat.succ_mul] at h

theorem capacity (hL : 0 < L) {k : ℕ} (f : Fin k ↪o Fin (X.run xs).length)
    (s : Finset (Fin k)) (i : Fin xs.length) (hi : ∀ t ∈ s, X.index hL xs (f t) = i) :
    s.card ≤ L := by
  have hb : s.card ≤ (range L).card := by
    apply card_le_card_of_injOn (fun t => (f t).val - i.val * L)
    · intro t ht
      have h := X.interval hL (hi t ht)
      exact mem_range.mpr (by dsimp; omega)
    · intro t ht u hu he
      have ha := X.interval hL (hi t ht)
      have hb := X.interval hL (hi u hu)
      exact f.injective (Fin.ext (by dsimp at he; omega))
  simpa using hb

end Bank

/-- Integer thresholds for every pair of contiguous spans of these two words. -/
def Apart (L R : ℕ) (α : ℝ) (u v : List B) : Prop :=
  ∀ o a p b : ℕ, o + a ≤ u.length → p + b ≤ v.length →
    L ≤ a * R → L ≤ b * R → α ≤ fbar (crop u o a) (crop v p b)

def Separated (X : Bank I B L) (Y : Bank J B L) (xs : List I) (ys : List J)
    (a : I → A) (b : J → A) (R : ℕ) (α : ℝ) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ ys, a i ≠ b j → Apart L R α (X.word i) (Y.word j)
end ToralAbC.Symbolic.Replacement
