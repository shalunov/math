import IU1077TorsionFold
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
include hh

theorem folded_ends {x h : G} (t : IsOfFinOrder x) (u : IsOfFinOrder (h*x)) :
    W.d (h*x) x ≤ W.d 1 x + 2*W.d 1 h + 4*δ := by
  have k := hh (h*x) x 1 x⁻¹
  have f := W.torsion_fold hh t
  have e := W.torsion_fold hh u
  have l := W.d_triangle (h*x) (h*x)⁻¹ x⁻¹
  have m := W.d_triangle 1 h (h*x)
  have b : W.d 1 x⁻¹ = W.d 1 x := by
    rw [← W.d_left x 1,mul_inv_cancel,mul_one,W.d_symm]
  have c : W.d 1 h⁻¹ = W.d 1 h := by
    rw [← W.d_left h 1,mul_inv_cancel,mul_one,W.d_symm]
  rw [W.d_symm (h*x) (h*x)⁻¹,mul_inv_rev,W.d_symm (x⁻¹*h⁻¹) x⁻¹,W.length_translate,c] at l
  rw [mul_inv_rev] at e
  rw [W.length_translate] at m
  rw [W.d_symm (h*x) 1,W.d_symm x x⁻¹,W.d_symm x 1,b] at k
  omega

theorem folded_middle {x h p : G} (t : IsOfFinOrder x) (u : IsOfFinOrder (h*x))
    (cut : W.d 1 p + W.d p x = W.d 1 x)
    (lo : 3*W.d 1 h ≤ W.d 1 p)
    (hi : W.d 1 x + 6*W.d 1 h + 6*δ ≤ 2*W.d p x) :
    W.d 1 (h*p) + W.d (h*p) x ≤ W.d 1 x + 4*δ := by
  have endpt := W.folded_ends hh t u
  have e := hh (h*p) x h (h*x)
  rw [W.d_symm (h*p) h,W.length_translate,W.length_translate,W.d_left,W.d_symm x (h*x),W.d_symm x h] at e
  have g := hh 1 (h*p) h x
  rw [W.d_symm (h*p) h,W.length_translate] at g
  have a := W.d_triangle 1 h x
  have b := W.d_triangle h (h*p) x
  rw [W.length_translate] at b
  have c := W.d_triangle 1 h (h*p)
  rw [W.length_translate] at c
  have f := W.d_triangle (h*p) (h*x) x
  rw [W.d_left] at f
  have z := W.d_triangle h 1 x
  rw [W.d_symm h 1] at z
  have k := W.d_triangle 1 (h*p) x
  omega

end
end IU1077.Alphabet
