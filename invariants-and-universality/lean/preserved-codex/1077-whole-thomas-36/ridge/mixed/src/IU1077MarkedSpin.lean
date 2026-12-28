import IU1077MarkedJump
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
open scoped Pointwise

variable (hh : W.FourPoint δ)
include hh
theorem nearer {a b x : G} (off : b ∉ track t a)
    (big : 20*A.D < A.lens a x b) :
    W.d x (A.post a x) < W.d x (A.post b x) := by
  have r := A.separated off (A.post_mem b x) (A.origin b)
  have j : A.lens a x b ≤ A.lens a x (A.post b x) + A.lens a (A.post b x) b :=
    W.d_triangle ..
  have k := A.long_gap hh (show 12*A.D < A.lens a x (A.post b x) by omega)
  omega

variable {K : ℕ}

/-- A second spinning family. Its subgroups rotate by the new
mixed word itself, with exponent one. -/
def turns (big : 2*(K+100*(20*A.D)) < A.D*m) : Spin G K where
  d := A.lens
  R := wheel t 1
  e := 20*A.D
  zero _ _ := W.d_zero.mpr rfl
  sym _ _ _ := W.d_symm _ _
  tri _ _ _ _ := W.d_triangle _ _ _
  left := A.lens_left
  move := wheel_left t 1
  turn := by
    intro a r hr x y
    rw [lens,A.post_jump hr,A.post_jump hr,W.d_left]
    rfl
  large := by
    intro a r hr ne x
    have z := big
    have := A.jump_lower hr ne x
    omega
  apart := by
    intro a b ne x e
    have z := A.nearer hh (fun h => ne (wheel_same t 1 h)) e
    exact le_of_not_gt (fun h => z.asymm (A.nearer hh (fun k => ne (wheel_same t 1 k).symm) h))
  thin := by
    intro a b r ne hr
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hr
    have z : r*a ∈ A.rail a := by
      refine ⟨0+k*m,?_⟩
      dsimp only
      rw [A.seq.periodic,A.seq.zero,mul_one,← hk,pow_one,← map_zpow,
        MulAut.conj_apply,inv_mul_cancel_right]
    have l := A.separated (fun k => ne (wheel_same t 1 k).symm) (A.origin a) z
    omega

variable (big : 2*(K+100*(20*A.D)) < A.D*m)
include big in
theorem turns_local : (A.turns hh big).LocalBound W := by
  intro a x b hb
  have q : W.d 1 b ≤ 1 := W.d_le.mpr (by
    rw [inv_one,one_mul,Alphabet.ball,pow_one]; exact hb)
  have r := A.lens_bound hh a x (x*b)
  rw [W.length_translate] at r
  change A.lens a x (x*b) ≤ 20*A.D
  have := A.margin
  omega

end
end IU1077.Spin.Marking
