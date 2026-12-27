import IUFields

/-! Separation estimates for arbitrary increasing matches of distinct Feldman patterns,
before any lifting of the estimate through a substitution. -/
noncomputable section
namespace ToralAbC.Symbolic.Feldman

def run (s T k : ℕ) := T*s^(2*(k+1))
def letter (s r x : ℕ) := (x/r) % s

theorem runs_pos {s T : ℕ} (hs : 0 < s) (ht : 0 < T) (k : ℕ) : 0 < run s T k :=
  Nat.mul_pos ht (pow_pos hs _)

theorem runs_grow {s T i j : ℕ} (hs : 0 < s) (h : i < j) :
    s*s*run s T i ≤ run s T j := by
  unfold run
  rw [show s*s*(T*s^(2*(i+1))) = T * s^(2*(i+1)+2) by rw [pow_add]; ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by omega))

theorem many_runs {s T M : ℕ} (hs : 0 < s) (r : Fin M) :
    s^3*run s T r.val ≤ span s M T := by
  unfold span digits run
  rw [show s^3*(T*s^(2*(r.val+1))) = s^(3+2*(r.val+1))*T by rw [pow_add]; ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by omega))

private theorem same_run_step {s r x x' : ℕ} (hs : 1 ≤ s) (hr : 0 < r)
    (hx : x < x') (he : letter s r x = letter s r x') :
    s + x + (s-1)*(x%r) ≤ x' + (s-1)*(x'%r) := by
  have h0 := Nat.mod_add_div x r
  have h1 := Nat.mod_add_div x' r
  have v0 : (s-1)*(x%r) + (x%r) = s*(x%r) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
  have v1 : (s-1)*(x'%r) + (x'%r) = s*(x'%r) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
  rcases (Nat.div_le_div_right hx.le : x/r ≤ x'/r).eq_or_lt with eql|lt
  · have hm : x%r+1 ≤ x'%r := by rw [eql] at h0; omega
    rw [eql] at h0
    linarith [Nat.mul_le_mul_left s hm]
  · unfold letter at he
    have hh : x/r+s ≤ x'/r := by
      have hu := Nat.mod_add_div (x/r) s
      have hv := Nat.mod_add_div (x'/r) s
      rw [he] at hu
      have ht : x/r/s < x'/r/s := by
        by_contra! h
        have := Nat.mul_le_mul_left s h
        omega
      linarith [Nat.mul_le_mul_left s (show x/r/s+1 ≤ x'/r/s from ht)]
    linarith [Nat.mul_le_mul_left r hh,Nat.mul_le_mul_left s
      (show x%r+1 ≤ r from Nat.mod_lt x hr),Nat.zero_le (s*(x'%r))]

private theorem match_step {s r R x y x' y' : ℕ} (hs : 1 ≤ s) (hr : 0 < r)
    (hx : x < x') (hy : y < y') (he : letter s r x = letter s R y)
    (he' : letter s r x' = letter s R y') :
    s + x + (s-1)*(x%r) + s*r*(y/R) ≤ x' + (s-1)*(x'%r) + s*r*(y'/R) := by
  rcases (Nat.div_le_div_right hy.le : y/R ≤ y'/R).eq_or_lt with eq|lt
  · have h := same_run_step hs hr hx (he.trans ((congrArg (fun a => a % s) eq).trans he'.symm))
    rw [eq]
    exact Nat.add_le_add_right h _
  · have v : (s-1)*(x%r) ≤ s*(x%r) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    linarith [Nat.mul_le_mul_left s (show x%r+1 ≤ r from Nat.mod_lt _ hr),
      Nat.mul_le_mul_left (s*r) (show y/R+1 ≤ y'/R from lt),Nat.zero_le ((s-1)*(x'%r))]

/-- Match positions are arbitrary, with no restriction on the number or size of skips.
For m+1 paired symbols, x m - x 0 and y m - y 0 are the two spans. -/
theorem matching_bound {s r R : ℕ} (hs : 1 ≤ s) (hr : 0 < r) (hg : s*s*r ≤ R)
    (x y : ℕ → ℕ) (m : ℕ)
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, y i < y (i+1))
    (he : ∀ i ≤ m, letter s r (x i) = letter s R (y i)) :
    s*s*m + s*x 0 + y 0 ≤ s*x m + y m + 2*s*s*r := by
  have h : s*m + x 0 + (s-1)*(x 0%r) + s*r*(y 0/R) ≤
      x m + (s-1)*(x m%r) + s*r*(y m/R) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
        (fun i hi => he i (by omega))
      have hh := match_step hs hr (hx m (by omega)) (hy m (by omega))
        (he m (by omega)) (he (m+1) le_rfl)
      linarith
  have hm : y 0 ≤ y m := by
    clear hx he h
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (ih (fun i hi => hy i (by omega))).trans (hy m (by omega)).le
  have le : y 0/R ≤ y m/R := Nat.div_le_div_right hm
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  rw [hd] at h
  have ht : (s-1)*(x m%r) ≤ s*r :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mod_lt _ hr).le
  have hh : s*m + x 0 ≤ x m + s*r + s*r*d := by
    linarith [Nat.zero_le ((s-1)*(x 0%r))]
  by_cases hzero : d = 0
  · subst d
    rw [mul_zero,add_zero] at hh
    linarith [Nat.mul_le_mul_left s hh,Nat.zero_le (s*s*r)]
  · have hR : 0 < R := lt_of_lt_of_le (by positivity) hg
    have h1 := Nat.mod_add_div (y m) R
    rw [hd] at h1
    have hw := Nat.mul_le_mul_right (d-1) hg
    have hd' : d-1+1 = d := by omega
    have h2 := Nat.mod_add_div (y 0) R
    have ht' : s*s*r*d + y 0 ≤ y m + s*s*r := by
      have h3 : s*s*r*(d-1)+s*s*r = s*s*r*d := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hd']
      have h4 : R*(d-1)+R = R*d := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hd']
      linarith [Nat.mod_lt (y 0) hR,Nat.zero_le (y m%R)]
    linarith [Nat.mul_le_mul_left s hh]

end ToralAbC.Symbolic.Feldman

namespace ToralAbC.Symbolic.Feldman
variable {s r R T M : ℕ}

theorem disjoint_runs (hs : 8 ≤ s) (hr : 0 < r) (hg : s*s*r ≤ R) (x y m : ℕ)
    (hm : 4*r ≤ m) (he : ∀ i ≤ m, letter s r (x+i) = letter s R (y+i)) : False := by
  have b := matching_bound (by omega : 1 ≤ s) hr hg (fun i => x+i) (fun i => y+i) m
    (fun _ _ => by omega) (fun _ _ => by omega) he
  have one : 4*(s+1) ≤ s*s := by nlinarith
  have hn : 0 < s*s*m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  linarith [Nat.mul_le_mul_right m one, Nat.mul_le_mul_left (s*s) hm]

theorem disjoint (hs : 8 ≤ s) (ht : 0 < T) {i j : Fin M} (h : i ≠ j)
    (x y m : ℕ) (hm : span s M T ≤ 2*(m+1))
    (he : ∀ l ≤ m, letter s (run s T i.val) (x+l) = letter s (run s T j.val) (y+l)) :
    False := by
  have hs' : 0 < s := by omega
  have hd (t : Fin M) : 4*run s T t.val ≤ m := by
    have hh := many_runs (T := T) hs' t
    have hl : 12 ≤ s^3 := le_trans (by decide : 12 ≤ (8:ℕ)^3) (Nat.pow_le_pow_left hs _)
    have h0 := runs_pos hs' ht t.val
    linarith [Nat.mul_le_mul_right (run s T t.val) hl]
  rcases lt_or_gt_of_ne h with hij|hji
  · exact disjoint_runs hs (runs_pos hs' ht _) (runs_grow hs' hij) x y m (hd _) he
  · exact disjoint_runs hs (runs_pos hs' ht _) (runs_grow hs' hji) y x m (hd _)
      (fun l hl => (he l hl).symm)

theorem last_digit (hs : 8 ≤ s) (ht : 0 < T) (i : Fin M) :
    letter s (run s T i.val) (span s M T - 1) = s-1 := by
  have hs' : 0 < s := by omega
  let r := run s T i.val
  have hr : 0 < r := runs_pos hs' ht _
  have hdiv : s*r ∣ span s M T := by
    have hi := i.isLt
    change s*(T*s^(2*(i.val+1))) ∣ s^(2*M+3)*T
    rw [show s*(T*s^(2*(i.val+1))) = s^(2*(i.val+1)+1)*T by rw [pow_succ];ring]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow s (by omega)) T
  obtain ⟨c,hc⟩ := hdiv
  have hC : 0 < span s M T := Nat.mul_pos (pow_pos hs' _) ht
  have hp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ hC : 0 < s*r*c)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have e : (span s M T - 1) / r = s-1+s*d := by
    refine ((Nat.div_mod_unique hr (a := span s M T - 1) (d := s-1+s*d)
      (c := r-1)).mpr ⟨?_,by omega⟩).1
    have eq : (r-1) + r*(s-1+s*d) + 1 = s*r*(d+1) := by
      have hx : r*(s-1)+r = r*s := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hs']
      linarith [show r-1+1 = r by omega]
    rw [Nat.succ_eq_add_one] at hc
    rw [← hc] at eq; omega
  unfold letter
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
end ToralAbC.Symbolic.Feldman
