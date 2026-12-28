import IU1077MarkerCode
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

def scale (M m : ℕ) := 200*M*(m+1)
def level (M m : ℕ) (i : ℕ) := scale M m + 20*M*i

theorem scale_bound (M m : ℕ) : 200*M ≤ scale M m := by
  rw [scale,Nat.mul_succ]
  omega

theorem level_bound {m i : ℕ} (M : ℕ) (hi : i < m) :
    scale M m ≤ level M m i ∧ level M m i + 4*M ≤ 2*scale M m := by
  have r := Nat.mul_le_mul_left M hi.le
  unfold level scale
  rw [Nat.mul_succ,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem level_eq {m i j M x y : ℕ}
    (hx : level M m i < x ∧ x ≤ level M m i + 4*M)
    (hy : level M m j < y ∧ y ≤ level M m j + 4*M)
    (e : x ≤ y + 6*M ∧ y ≤ x + 6*M) : i = j := by
  have f : M*(i+1) ≤ M*j ∨ M*(j+1) ≤ M*i ∨ i = j := by
    rcases lt_trichotomy i j with q|q|q
    · exact .inl (Nat.mul_le_mul_left M q)
    · exact .inr (.inr q)
    exact .inr (.inl (Nat.mul_le_mul_left M q))
  rw [Nat.mul_succ,Nat.mul_succ] at f
  unfold level at hx hy
  rw [Nat.mul_assoc] at hx hy
  omega

variable {G : Type} [Group G] {K M m : ℕ} (P : Spin G K)

theorem marked_scan (z : ℤ → G) (a : ∀ i, P.Launch (z i) M)
    (l : ∀ i, 100*M < P.d 1 1 (z i)) :
    P.Marked M (scan z) where
  size := (a 0).size
  move i := by
    rw [scan_succ]
    exact fun e => (a i).diff ((P.spin_left _ _ (scan z i)).mp (by rw [mul_one]; exact e))
  large i := by
    rw [jump,scan_succ,← P.left (scan z i)⁻¹,inv_mul_cancel,inv_mul_cancel_left]
    exact l i
  small i x e := by
    rw [scan_succ,← P.left (scan z i)⁻¹,inv_mul_cancel,inv_mul_cancel_left]
    apply (a i).other
    intro t
    have := (P.spin_left _ _ (scan z i)).mpr t
    rw [mul_one,mul_inv_cancel_left] at this
    exact e this

end
end IU1077.Spin
