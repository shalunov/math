import CHTest

/-! Encoder-insensitive matching. Split the fast pattern into periods
and observe that an entire such period fits integrally into the slow
run grid. Inside an occupied pair of periods the fast remainder is
strictly increasing. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {s r R m : ℕ}

def stamp (s r x y : ℕ) := r * (x/(r*s) + y/(r*s)) + x%r

theorem stamp_lt (hr : 0 < r) (hdiv : r*s ∣ R)
    {x y x' y' : ℕ} (hx : x < x') (hy : y < y')
    (he : letter s R y = letter s R y' → letter s r x = letter s r x') :
    stamp s r x y < stamp s r x' y' := by
  unfold stamp
  have ha : x/(r*s) ≤ x'/(r*s) := Nat.div_le_div_right hx.le
  have hb : y/(r*s) ≤ y'/(r*s) := Nat.div_le_div_right hy.le
  by_cases hh : x/(r*s) = x'/(r*s) ∧ y/(r*s) = y'/(r*s)
  · obtain ⟨k,rfl⟩ := hdiv
    have he' : letter s (r*s*k) y = letter s (r*s*k) y' := by
      rw [letter,letter,← Nat.div_div_eq_div_mul y (r*s) k,← Nat.div_div_eq_div_mul y' (r*s) k,hh.2]
    have hd := he he'
    have hv : x/r = x'/r := by
      have hq : x/r/s = x'/r/s := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,hh.1]
      unfold letter at hd
      have hn := Nat.mod_add_div (x/r) s
      rw [hq,hd,Nat.mod_add_div] at hn
      exact hn.symm
    have h₀ := Nat.mod_add_div x r
    rw [hv] at h₀
    rw [hh.1,hh.2]
    have := Nat.mod_add_div x' r
    omega
  · have hp := Nat.mul_le_mul_left r (show x/(r*s)+y/(r*s)+1 ≤ x'/(r*s)+y'/(r*s) by omega)
    rw [Nat.mul_succ] at hp
    have := Nat.mod_lt x hr
    omega

theorem period_cost (hs : 0 < s) (hr : 0 < r) (hdiv : r*s ∣ R)
    (x y : ℕ → ℕ) (m : ℕ) (hx : ∀ i < m, x i < x (i+1))
    (hy : ∀ i < m, y i < y (i+1))
    (he : ∀ i < m, letter s R (y i) = letter s R (y (i+1)) →
      letter s r (x i) = letter s r (x (i+1))) :
    s*(m+1)+x 0+y 0 ≤ x m+y m+3*(r*s) := by
  have hm : m + stamp s r (x 0) (y 0) ≤ stamp s r (x m) (y m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
        (fun i hi => he i (by omega))
      have hk := stamp_lt hr hdiv (hx m (by omega)) (hy m (by omega)) (he m (by omega))
      omega
  have h := Nat.mul_le_mul_left s hm
  unfold stamp at h
  have hr' := Nat.mul_le_mul_left s (show x m % r + 1 ≤ r from Nat.mod_lt _ hr)
  have hp := Nat.mul_pos hr hs
  linarith [Nat.mod_add_div (x 0) (r*s),Nat.mod_add_div (y 0) (r*s),
    Nat.mod_lt (x 0) hp,Nat.mod_lt (y 0) hp,Nat.div_mul_le_self (x m) (r*s),
    Nat.div_mul_le_self (y m) (r*s),Nat.zero_le (s*(x 0%r))]

theorem cell_rate {N c : ℕ} (hc : 0 < c) (hs : 8 ≤ s) (r q : Fin N) (hne : r ≠ q)
    (x y : ℕ → ℕ) (m : ℕ) (hx : ∀ i < m, x i < x (i+1))
    (hy : ∀ i < m, y i < y (i+1))
    (he : ∀ i < m, letter s (Feldman.run s c r.val) (x i) = letter s (Feldman.run s c r.val) (x (i+1)) ↔
      letter s (Feldman.run s c q.val) (y i) = letter s (Feldman.run s c q.val) (y (i+1))) :
    s*(m+1)+x 0+y 0 ≤ x m+y m+span s N c := by
  have hp : 0 < s := by omega
  have aux (a b : Fin N) (hab : a < b) (u v : ℕ → ℕ)
      (hu : ∀ i < m, u i < u (i+1)) (hv : ∀ i < m, v i < v (i+1))
      (he' : ∀ i < m, letter s (Feldman.run s c b.val) (v i) = letter s (Feldman.run s c b.val) (v (i+1)) →
      letter s (Feldman.run s c a.val) (u i) = letter s (Feldman.run s c a.val) (u (i+1))) :
      s*(m+1)+u 0+v 0 ≤ u m+v m+span s N c := by
    have hd : Feldman.run s c a.val * s ∣ Feldman.run s c b.val := by
      have := Fin.lt_def.mp hab
      simp only [Feldman.run,mul_assoc,← pow_succ]
      apply mul_dvd_mul_left
      exact pow_dvd_pow s (by omega)
    have hc := period_cost hp (runs_pos hp hc a.val) hd u v m hu hv he'
    have ht : 3*s ≤ s^3 := by
      have := Nat.mul_le_mul_right s (show 3 ≤ s*s by nlinarith)
      linarith
    exact hc.trans (Nat.add_le_add_left
      (le_trans (by nlinarith [Nat.mul_le_mul_right (Feldman.run s c a.val) ht])
        (many_runs (T:=c) hp a)) _)
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux _ _ h x y hx hy fun i hi => (he i hi).mpr
  · have := aux _ _ h y x hy hx fun i hi => (he i hi).mp
    omega

end ToralAbC.Nested.Channel
