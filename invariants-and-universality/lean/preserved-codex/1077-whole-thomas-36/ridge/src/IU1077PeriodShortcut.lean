import IU1077TrackLength
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

include hh

theorem displace_pair {x y p q : G} (hc : Commute x y) {S : ℕ}
    (h : W.d 1 p + W.d p q + W.d y q ≤ W.d 1 y + S) :
    W.d p (x*p) ≤ W.d 1 x + S + 2*δ ∧ W.d q (x*q) ≤ W.d 1 x + S + 2*δ := by
  have e : W.d y (x*y) ≤ W.d 1 x := by rw [hc.eq,W.length_translate]
  have hx : W.d 1 (x*1) ≤ W.d 1 x := by rw [mul_one]
  have t := W.d_triangle p q y
  have z := W.d_triangle 1 p q
  rw [W.d_symm y q] at h
  constructor
  · exact W.displacement hh hx e (by omega)
  exact W.displacement hh hx e (by omega)

/-- A marked subsegment of a periodic path is shortened by closing
its ends with a rotation. The new representative may have a different
base point. -/
theorem shortcut {x p q r : G} {S T i : ℕ}
    (h : W.d 1 p + W.d p q + W.d (x^i) q ≤ W.d 1 (x^i) + S)
    (best : ∀ z : G, W.d 1 x ≤ W.d z (x*z))
    (hr : W.d (r*p) q ≤ T)
    (lo : S+T+10*δ < W.d p q)
    (hi : W.d p q + S+T+10*δ < 2*W.d 1 x)
    (big : 12*δ+4 ≤ W.d 1 x) :
    W.d (r*p) (x*p) < W.d 1 x := by
  have b := W.power_increment hh big best i
  have k := hh q (x*p) 1 (x^(i+1))
  rw [W.d_symm q 1,W.d_symm (x*p) 1,pow_succ',W.d_left] at k
  rw [pow_succ'] at b
  have l := W.d_triangle 1 p q
  have m := W.d_triangle p q (x^i)
  rw [W.d_symm q (x^i)] at m
  have t := W.d_triangle q (x^i) (x*x^i)
  rw [W.d_symm q (x^i),← pow_succ',pow_succ,W.length_translate] at t
  rw [← pow_succ',pow_succ] at k b
  have := W.length_mul x p
  have := W.d_triangle (r*p) q (x*p)
  omega

end
end IU1077.Alphabet
