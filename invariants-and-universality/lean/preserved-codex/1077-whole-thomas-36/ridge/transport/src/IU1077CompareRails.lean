import IU1077LiftMixed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {B : ℕ} (hh : W.FourPoint δ) (l : 50000*(B+1) ≤ m)
  {E : Type} [Group E] (f : G →* E) (he : f.ker = normalClosure ({t} : Set G))

theorem near_view {a x y z : G} (d : W.d (x*z) (y*z) ≤ B) :
    W.d z (A.post (x⁻¹*a) z) ≤ W.d z (A.post (y⁻¹*a) z) + (B+5*A.D) := by
  have u := A.post_gate a (x*z) (A.post_mem a (y*z))
  have v := W.d_triangle (x*z) (y*z) (A.post a (y*z))
  have sh (b : G) : W.d z (A.post (b⁻¹*a) z) = W.d (b*z) (A.post a (b*z)) := by
    rw [← W.d_left b z,← A.post_left,mul_inv_cancel_left]
  rw [sh,sh]
  omega

theorem view (a x z : G) : A.lens (x⁻¹*a) 1 z = A.lens a x (x*z) := by
  rw [← A.lens_left x (x⁻¹*a),mul_inv_cancel_left,mul_one]

include hh
theorem comparable {x a b : G} (ne : b ∉ track t a)
    (near : W.d x (A.post b x) ≤ W.d x (A.post a x) + B) :
    A.lens a x b ≤ B+18*A.D := by
  have m := A.separated ne (A.post_mem b x) (A.origin b)
  have p : A.lens a x b ≤ A.lens a x (A.post b x) + A.lens a (A.post b x) b :=
    W.d_triangle ..
  by_cases l : 12*A.D < A.lens a x (A.post b x)
  · have := A.long_gap hh l
    omega
  omega

theorem same_period {x y a b : G}
    (p : B+60*A.D < A.lens a x y) (q : B+60*A.D < A.lens b x y)
    (d : W.d y (A.post a y) ≤ W.d y (A.post b y) + (B+5*A.D))
    (e : W.d y (A.post b y) ≤ W.d y (A.post a y) + (B+5*A.D)) :
    b ∈ track t a := by
  by_contra ne
  have nb : a ∉ track t b := fun he => ne ((track_move t _ _ he) ▸ based_track t b)
  have u := A.comparable hh ne e
  have v := A.comparable hh nb d
  have h (i j) : A.lens i x y ≤ A.lens i x j + A.lens i y j :=
    (W.d_triangle _ _ _).trans (Nat.add_le_add_left ((W.d_symm _ _).le) _)
  have := h a b
  have := h b a
  exact (A.nearer hh ne (x := x) (by omega)).asymm (A.nearer hh nb (by omega))

theorem optimal {x y r a : G} (best : W.d x y ≤ W.d (r*x) y)
    (hr : r ∈ wheel t 1 a) :
    A.lens a x y ≤ A.lens a (r*x) y + 20*A.D := by
  by_cases big : 12*A.D < A.lens a x y
  · have v := A.long_gap hh big
    have j := W.d_triangle (r*x) (A.post a (r*x)) (A.post a y)
    have k := best.trans (W.d_triangle (r*x) (A.post a y) y)
    rw [W.d_symm (A.post a y) y] at k
    unfold lens at *
    rw [A.post_jump hr,W.d_left] at j
    rw [A.post_jump hr]
    omega
  omega

end
end IU1077.Spin.Marking
