import NTNRead

/-! Sum the cost of arbitrarily displaced increasing matches over many
successive cells. At a change in either index, charge the next local error
to a new cell. This does not require aligned or gapless matching. -/
noncomputable section
namespace ToralAbC.Nested.Slide
open Symbolic Feldman

theorem rate {s t N : ℕ} (hs : 8 ≤ s) (ht : 0 < t) (r q : Fin N) (hne : r ≠ q)
    (x y : ℕ → ℕ) (m : ℕ)
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, y i < y (i+1))
    (hE : ∀ i ≤ m, letter s (run s t r.val) (x i) = letter s (run s t q.val) (y i)) :
    s*(m+1)+x 0+y 0 ≤ x m+y m+span s N t := by
  have aux (u v : Fin N) (h : u.val < v.val) (a b : ℕ → ℕ)
      (ha : ∀ i < m, a i < a (i+1)) (hb : ∀ i < m, b i < b (i+1))
      (he : ∀ i ≤ m, letter s (run s t u.val) (a i) = letter s (run s t v.val) (b i)) :
      s*(m+1)+a 0+b 0 ≤ a m+b m+span s N t := by
    have hr := runs_pos (show 0 < s by omega) ht u.val
    have hh := matching_bound (by omega : 1 ≤ s) hr (runs_grow (by omega) h) a b m ha hb he
    have hm : b 0 ≤ b m := by
      clear ha he hh hx hy hE
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (ih fun i hi => hb i (by omega)).trans (hb m (by omega)).le
    have hl : 2*s*s*run s t u.val+s*s ≤ s*span s N t := by
      have h₁ : 3*s*s ≤ s^3 := by nlinarith [Nat.mul_le_mul_right (s*s) hs]
      have h₂ := (Nat.mul_le_mul_right (run s t u.val) h₁).trans (many_runs (by omega) u (T := t))
      linarith [Nat.le_mul_of_pos_right (s*s) hr,
        Nat.le_mul_of_pos_left (span s N t) (show 0 < s by omega)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    have hm₁ : b m + s*b 0 ≤ s*b m + b 0 := by nlinarith [Nat.mul_le_mul_right (b m-b 0) (show 1 ≤ s by omega)]
    linarith
  rcases lt_or_gt_of_ne (show r.val ≠ q.val from fun h => hne (Fin.ext h)) with h|h
  · exact aux r q h x y hx hy hE
  · linarith [aux q r h y x hy hx (fun i hi => (hE i hi).symm)]

theorem accumulate {s C : ℕ} (_hc : 0 < C) (x y : ℕ → ℕ) (m : ℕ)
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, y i < y (i+1))
    (he : ∀ a b, a ≤ b → b ≤ m → x a/C=x b/C → y a/C=y b/C →
      s*(b-a+1)+x a+y a ≤ x b+y b+C) :
    s*(m+1) ≤ x m+y m+C*(x m/C+y m/C+1) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have ex : ∃ a, x a/C=x m/C ∧ y a/C=y m/C := ⟨m,rfl,rfl⟩
    let a := Nat.find ex
    have ha : a ≤ m := Nat.find_min' ex ⟨rfl,rfl⟩
    have hh := he a m ha le_rfl (Nat.find_spec ex).1 (Nat.find_spec ex).2
    cases h : a with
    | zero =>
      rw [h,Nat.sub_zero] at hh
      have h₁ : C ≤ C*(x m/C+y m/C+1) := Nat.le_mul_of_pos_right C (Nat.zero_lt_succ (x m/C+y m/C))
      omega
    | succ i =>
      have hi : i < m := by omega
      have h₀ := ih i hi (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))
        (fun j k hj hk => he j k hj (by omega))
      have hhx : x i/C ≤ x m/C :=
        (Nat.div_le_div_right (hx i hi).le).trans_eq (h ▸ (Nat.find_spec ex).1 : x (i+1)/C = _)
      have hhy : y i/C ≤ y m/C :=
        (Nat.div_le_div_right (hy i hi).le).trans_eq (h ▸ (Nat.find_spec ex).2 : y (i+1)/C = _)
      have hn : ¬ (x i/C=x m/C ∧ y i/C=y m/C) := Nat.find_min ex (by change i < a;omega)
      have hle := Nat.mul_le_mul_left C (show x i/C+y i/C+1 ≤ x m/C+y m/C by omega)
      have heq : s*(m+1) = s*(i+1)+s*(m-a+1) := by
        rw [← mul_add];congr 1;omega
      have hax : x i < x a := h.symm ▸ hx i hi
      have hay : y i < y a := h.symm ▸ hy i hi
      rw [heq,mul_add C _ 1,mul_one]
      omega

end ToralAbC.Nested.Slide
