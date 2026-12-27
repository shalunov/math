import FAJump

/-! A bound for matches in a fine cell. Only the within-side equality
relations on the matched subsequences need to agree. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m r R t n : ℕ}

theorem fast (hr : 0 < r) (hg : 8*r ≤ R)
    (x y : Fin m → ℕ) (hm : 0 < m) (hx : StrictMono x) (hy : StrictMono y)
    (he : ∀ i j, letter 8 R (y i) = letter 8 R (y j) →
      letter 8 r (x i) = letter 8 r (x j)) :
    ∃ i j, 8*m + x i + y i ≤ x j + y j + 16*r := by
  have inc (z : Fin m → ℕ) (hz : StrictMono z) (i : ℕ) (hi : i < m - 1) :
      extend z i < extend z (i+1) := by
    rw [extend_at z i (by omega), extend_at z (i+1) (by omega)]
    exact hz (Fin.lt_def.mpr (Nat.lt_succ_self i))
  have h := potential (R := R) hr (extend x) (extend y) (m-1) (inc _ hx) (inc _ hy)
    (by
      intro i hi
      rw [extend_at x i (by omega), extend_at x (i+1) (by omega),
        extend_at y i (by omega), extend_at y (i+1) (by omega)]
      exact he _ _)
  rw [extend_at x 0 hm, extend_at y 0 hm,
    extend_at x (m-1) (by omega), extend_at y (m-1) (by omega)] at h
  let a : Fin m := ⟨0,hm⟩
  let b : Fin m := ⟨m-1,by omega⟩
  have cost := run_cost hr hg (hy.monotone (show a ≤ b from Nat.zero_le _))
  have rem := Nat.mod_lt (x b) hr
  refine ⟨a,b,?_⟩
  change 8*(m-1) + x a + 8*r*(y a/R) ≤ x b + 7*(x b%r) + 8*r*(y b/R) at h
  omega

theorem fast_rate (ht : 0 < t) {a b : Fin n} (hab : a < b)
    (x y : Fin m → ℕ) (hm : 0 < m) (hx : StrictMono x) (hy : StrictMono y)
    (he : ∀ i j, letter 8 (run 8 t b.val) (y i) = letter 8 (run 8 t b.val) (y j) →
      letter 8 (run 8 t a.val) (x i) = letter 8 (run 8 t a.val) (x j)) :
    ∃ i j, 512*m + 64*(x i + y i) ≤ 64*(x j + y j) + 3 * span 8 n t := by
  have hr := runs_pos (by decide : 0 < 8) ht a.val
  have hg := runs_grow (T := t) (by decide : 0 < 8) (Fin.lt_def.mp hab)
  have hM := many_runs (T := t) (by decide : 0 < 8) a
  change 512 * run 8 t a.val ≤ span 8 n t at hM
  obtain ⟨i,j,h⟩ := fast hr (R := run 8 t b.val) (by omega) x y hm hx hy he
  exact ⟨i,j,by omega⟩

theorem encoded_rate (ht : 0 < t) {a b : Fin n} (hab : a ≠ b)
    (x y : Fin m → ℕ) (hm : 0 < m) (hx : StrictMono x) (hy : StrictMono y)
    (he : ∀ i j, letter 8 (run 8 t a.val) (x i) = letter 8 (run 8 t a.val) (x j) ↔
      letter 8 (run 8 t b.val) (y i) = letter 8 (run 8 t b.val) (y j)) :
    ∃ i j, 512*m + 64*(x i + y i) ≤ 64*(x j + y j) + 3 * span 8 n t := by
  rcases lt_or_gt_of_ne hab with h|h
  · exact fast_rate ht h x y hm hx hy fun i j => (he i j).mpr
  · obtain ⟨i,j,hh⟩ := fast_rate ht h y x hm hy hx fun i j => (he i j).mp
    exact ⟨i,j,by omega⟩
end ToralAbC.Symbolic.DepthOne.Fine
