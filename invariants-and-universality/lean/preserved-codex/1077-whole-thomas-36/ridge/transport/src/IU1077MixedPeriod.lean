import IU1077MixedInfinite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable (hh : W.FourPoint δ)
include hh
theorem control_period {a x : G} {i : ℕ}
    (big : 12*A.D < A.lens a 1 (x^i)) (out : x*a ∉ track t a) :
    A.lens a 1 (x^i) ≤ W.d 1 x + 30*A.D := by
  let p := A.post a 1
  let q := A.post a (x^i)
  have long := A.long_gap hh big
  obtain ⟨l,r⟩ := W.displace_pair hh ((Commute.refl x).pow_right i) long
  have z := A.separated out ((A.rail_left a x p).mpr (A.post_mem ..))
    ((A.rail_left a x q).mpr (A.post_mem ..))
  have u := A.post_gate a (x*p) (A.post_mem a 1)
  have v := A.post_gate a (x*q) (A.post_mem a (x^i))
  let y := A.post a (x*p)
  let b := A.post a (x*q)
  have f := W.d_triangle p y b
  have j := W.d_triangle p b q
  have k := W.d_triangle (x*p) y b
  have d := W.d_triangle (x*p) b (x*q)
  rw [W.d_left] at d
  change W.d (x*p) y + W.d y p ≤ W.d (x*p) p + _ at u
  change W.d (x*q) b + W.d b q ≤ W.d (x*q) q + _ at v
  rw [W.d_symm _ p,W.d_symm (x*p) p] at u
  rw [W.d_symm (x*q) q,W.d_symm (x*q) b] at v
  change W.d y b ≤ _ at z
  change W.d p (x*p) ≤ _ at l
  change W.d q (x*q) ≤ _ at r
  change W.d p q ≤ _
  have := A.margin
  omega

theorem periodic_rail {B i : ℕ} {x a r : G}
    (best : ∀ u, W.d 1 x ≤ W.d u (x*u))
    (best' : ∀ u, W.d 1 x ≤ W.d (r*u) (x*u))
    (hr : r ∈ wheel t 1 a)
    (big : A.threshold B < A.lens a 1 (x^i))
    (small : A.lens a r (x^i) ≤ 480*A.D) : x*a ∈ track t a := by
  by_contra out
  unfold threshold at big
  have l : 12*A.D < A.lens a 1 (x^i) := by omega
  have lim := A.control_period hh l out
  have z := A.long_gap hh l
  have foot : A.post a r = r*A.post a 1 := by simpa only [mul_one] using A.post_jump hr 1
  unfold lens at *
  rw [foot] at small
  have := A.margin
  exact (W.shortcut hh z best small (by omega) (by omega) (by omega)).not_ge (best' _)

end
end IU1077.Spin.Marking
