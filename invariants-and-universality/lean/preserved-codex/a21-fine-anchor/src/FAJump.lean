import DAAnchor

/-! The fast side only needs to repeat its digit when the slow side
stays in one run. Different encodings may identify different digits. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {r R x x' y y' : ℕ}

theorem repeat_step (hr : 0 < r) (hx : x < x')
    (he : letter 8 r x = letter 8 r x') :
    8 + x + 7 * (x % r) ≤ x' + 7 * (x' % r) := by
  have h := Nat.mod_add_div x r
  have h' := Nat.mod_add_div x' r
  rcases (Nat.div_le_div_right hx.le : x/r ≤ x'/r).eq_or_lt with eq | lt
  · rw [eq] at h
    omega
  · unfold letter at he
    have gap : x/r + 8 ≤ x'/r := by omega
    have hm := Nat.mul_le_mul_left r gap
    rw [Nat.mul_add, Nat.mul_comm r 8] at hm
    have := Nat.mod_lt x hr
    omega

theorem step (hr : 0 < r) (hx : x < x') (hy : y < y')
    (he : letter 8 R y = letter 8 R y' → letter 8 r x = letter 8 r x') :
    8 + x + 7 * (x%r) + 8*r*(y/R) ≤ x' + 7 * (x'%r) + 8*r*(y'/R) := by
  rcases (Nat.div_le_div_right hy.le : y/R ≤ y'/R).eq_or_lt with eq | lt
  · rw [eq]
    exact Nat.add_le_add_right (repeat_step hr hx (he (congrArg (· % 8) eq))) _
  · have h := Nat.mul_le_mul_left (8*r) (show y/R + 1 ≤ y'/R from lt)
    rw [Nat.mul_succ] at h
    have := Nat.mod_lt x hr
    omega

theorem run_cost (hr : 0 < r) (hg : 8*r ≤ R) (hy : y ≤ y') :
    8*r*(y'/R) + y ≤ 8*r*(y/R) + y' + 8*r := by
  rcases (Nat.div_le_div_right hy : y/R ≤ y'/R).eq_or_lt with eq | lt
  · rw [eq]; omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show y/R + 1 ≤ y'/R from lt)
  have hR : 0 < R := by omega
  have h₁ := Nat.lt_mul_div_succ y hR
  have h₂ := Nat.div_mul_le_self y' R
  have h₃ := Nat.mul_le_mul_right d hg
  rw [Nat.mul_comm _ R,hd,Nat.mul_add R] at h₂
  rw [hd, Nat.mul_add, Nat.mul_succ]
  omega

theorem potential (hr : 0 < r) (f g : ℕ → ℕ) (m : ℕ)
    (hx : ∀ i < m, f i < f (i+1)) (hy : ∀ i < m, g i < g (i+1))
    (he : ∀ i < m, letter 8 R (g i) = letter 8 R (g (i+1)) →
      letter 8 r (f i) = letter 8 r (f (i+1))) :
    8*m + f 0 + 8*r*(g 0/R) ≤ f m + 7*(f m%r) + 8*r*(g m/R) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hi := ih (fun i h => hx i (by omega)) (fun i h => hy i (by omega))
      (fun i h => he i (by omega))
    have h := step hr (hx m (by omega)) (hy m (by omega)) (he m (by omega))
    omega
end ToralAbC.Symbolic.DepthOne.Fine
