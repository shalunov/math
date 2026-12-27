import BRMass
import BRAccount

/-! Finite symbol-by-block replacement, with local assumptions on exactly
the supplied old words. No uniqueness of labels or decidable alphabet is required. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {A B I J : Type} {L k R : ℕ} {α : ℝ}
  {X : Bank I B L} {Y : Bank J B L} {xs : List I} {ys : List J}
  {a : I → A} {b : J → A}

theorem visited_charge (hL : 0 < L) (hr : 0 < R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Separated X Y xs ys a b R α) (M : Match (X.run xs) (Y.run ys) k)
    (c : (layout hL M).Used) :
    let G := layout hL M
    3 * (R : ℝ) * (2 * ((G.group c).card : ℝ)) ≤
    3 * R * (1 - α) * ↑(G.width M.left c + G.width M.right c) +
    3 * R * (2 * α) * (↑(if same xs ys a b c.val then (G.group c).card else 0) : ℝ) +
    7 * α * L := by
  intro G
  have N := G.cellMatch M c
  have hs := size_bounds N
  rw [G.slice_len, G.slice_len] at hs
  apply cell_charge hs.1 hs.2 hr hα hα'
  intro hne h₁ h₂
  obtain ⟨⟨o, ho, ex⟩, ⟨p, hp, ey⟩⟩ := old_spans hL M c
  have hlocal := sep (xs.get c.val.1) (List.get_mem _ _) (ys.get c.val.2)
    (List.get_mem _ _) hne o _ p _ ho hp h₁ h₂
  rw [← ex, ← ey] at hlocal
  have hn : 0 < (G.slice (X.run xs) M.left c).length + (G.slice (Y.run ys) M.right c).length := by
    rw [G.slice_len]
    exact Nat.add_pos_left (G.span_positive _ _) _
  have h := long_deficit N hlocal hn
  rw [G.slice_len, G.slice_len] at h
  exact h

theorem match_charge (hL : 0 < L) (hr : 0 < R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Separated X Y xs ys a b R α) (M : Match (X.run xs) (Y.run ys) k) :
    let N := xs.length + ys.length
    3 * (R : ℝ) * (2 * (k : ℝ)) ≤
      3 * R * (1 - α) * ((N : ℝ) * L) +
      3 * R * (2 * α) * ((L : ℝ) * best (xs.map a) (ys.map b)) + N * (7 * α * L) := by
  intro N
  let G := layout hL M
  refine total_charge (fun c : G.Used => (G.group c).card)
    (fun c => G.width M.left c + G.width M.right c)
    (fun c => if same xs ys a b c.val then (G.group c).card else 0)
    hα hα' G.mass ?_ (equal_mass hL M a b) (G.count.trans (Nat.sub_le _ _))
    (visited_charge hL hr hα hα' sep M)
  rw [sum_add_distrib]
  have hs := Nat.add_le_add (G.span_sum M.left) (G.span_sum M.right)
  exact hs.trans_eq (by rw [X.length, Y.length, ← Nat.add_mul])

/-- Strict Gerber–Kunde Lemma 14 estimate for two arbitrary finite lists
of occurrences, including either or both lists empty. -/
theorem replace_blocks (hL : 0 < L) (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Separated X Y xs ys a b R α) :
    α * fbar (xs.map a) (ys.map b) - 1 / R < fbar (X.run xs) (Y.run ys) := by
  have hr : 0 < R := by omega
  by_cases hz : xs.length + ys.length = 0
  · have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    rw [List.map_nil, List.map_nil, both_empty, mul_zero, zero_sub]
    exact lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) (fbar_nonneg _ _)
  have hN := Nat.pos_of_ne_zero hz
  obtain ⟨M⟩ := attained (X.run xs) (Y.run ys)
  have hu : (X.run xs).length + (Y.run ys).length = (xs.length + ys.length) * L := by
    rw [X.length, Y.length, Nat.add_mul]
  rw [fbar_eq (u := xs.map a) (v := ys.map b) (by simpa only [List.length_map] using hN),
    fbar_eq (u := X.run xs) (v := Y.run ys) (by rw [hu]; exact Nat.mul_pos hN hL),
    hu, List.length_map, List.length_map]
  exact normalize_charge hN hL hr hα' (match_charge hL hr hα hα' sep M)
end ToralAbC.Symbolic.Replacement
