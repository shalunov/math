import IU1077FoldCorridor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
include hh

theorem fold_displacement {x h p : G} (f : IsOfFinOrder h)
    (cut : W.d 1 p + W.d p x = W.d 1 x)
    (lo : 3*W.d 1 h + 8*δ ≤ W.d 1 p)
    (g : W.d 1 (h*p) + W.d (h*p) x ≤ W.d 1 x + 4*δ) :
    W.d p (h*p) ≤ 16*δ := by
  have radial : W.d 1 p ≤ W.d 1 (h*p) + W.d 1 h := by
    have k := W.d_triangle h 1 (h*p)
    rw [W.length_translate,W.d_symm h 1] at k
    omega
  have rev := W.d_triangle 1 h (h*p)
  rw [W.length_translate] at rev
  have a := W.terrain hh (k := W.d 1 h) (p := p) (by omega) g radial (by omega)
  have s := hh 1 (h*p) h p
  have t := hh h (h*p) 1 p
  rw [W.d_symm (h*p) p,W.d_symm (h*p) h,W.length_translate] at s
  rw [W.d_symm (h*p) p,W.d_symm h 1,W.length_translate,W.d_symm (h*p) 1] at t
  have l := W.d_triangle 1 (h⁻¹*p) (h*p)
  have m := W.d_triangle 1 (h*p) (h⁻¹*p)
  have v : W.d 1 (h⁻¹*p) = W.d h p := by
    rw [← W.d_left h 1,mul_one,mul_inv_cancel_left]
  rw [v] at l m
  rw [W.d_symm (h*p) (h⁻¹*p)] at m
  have e := W.fold_at hh f p
  have u := hh p (h*p) 1 x
  rw [W.d_symm p 1,W.d_symm (h*p) 1] at u
  omega

end
end IU1077.Alphabet
