import IU1077BridgeTurn
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

def Bend (p x y : G) (k : ℕ) := W.d x p + W.d y p ≤ W.d x y + k

theorem split_bend {x y p : G} {k : ℕ} (z : G) (h : W.FourPoint δ) (b : W.Bend p x y k) :
    W.Bend p x z (k+2*δ) ∨ W.Bend p z y (k+2*δ) := by
  have t := h x y z p
  rw [W.d_symm y z] at t
  unfold Bend at *
  omega

theorem from_end {x p : G} {k : ℕ} (y : G) (h : W.d x p ≤ k) :
    W.Bend p x y (2*k) ∧ W.Bend p y x (2*k) := by
  have t := W.d_triangle y x p
  rw [W.d_symm y x] at t
  unfold Bend
  rw [W.d_symm y x]
  omega

theorem extend_bend {x y z p : G} {k : ℕ} (h : W.d x z + W.d z y = W.d x y)
    (t : W.Bend p x z k ∨ W.Bend p z y k) : W.Bend p x y k := by
  have u := W.d_triangle x z p
  have v := W.d_triangle y z p
  rw [W.d_symm y z] at v
  unfold Bend at *
  omega

include hh line in
theorem bend_foot {a p x y : G} {k : ℕ} (hx : W.CloseTo w C δ a x)
    (hy : W.CloseTo w C δ a y) (h : W.Bend p x y k) :
    W.d p (W.foot w a p) ≤ 5*W.span w C δ + k := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  have t (z : G) (hz : z ∈ track w a) :
      W.d p (W.foot w a p) + W.d (W.foot w a p) z ≤
        W.d p z + (C+4*δ+1+W.d 1 w) := by
    have b := W.power_gate hh line (W.foot_origin w (a⁻¹*p)) (show a⁻¹*z ∈ zpowers w from hz)
    have e : W.foot w 1 (a⁻¹*p) = a⁻¹ * W.foot w a p := by
      simpa only [inv_mul_cancel] using W.foot_left w a⁻¹ a p
    rwa [e,W.d_left,W.d_left,W.d_left] at b
  have r := t u hu
  have s := t v hv
  have j := W.d_triangle x u v
  have j' := W.d_triangle x v y
  rw [W.d_symm v y] at j'
  have l := W.d_triangle u (W.foot w a p) v
  rw [W.d_symm u (W.foot w a p)] at l
  have m := W.d_triangle p x u
  have n := W.d_triangle p y v
  rw [W.d_symm p x] at m
  rw [W.d_symm p y] at n
  unfold Bend at h
  unfold span slack at *
  omega

end
end IU1077.Alphabet
