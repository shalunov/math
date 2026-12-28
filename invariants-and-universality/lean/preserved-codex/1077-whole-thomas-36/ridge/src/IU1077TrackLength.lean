import IU1077SpinShorten
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

include hh line

theorem long_track {a x y : G} (big : W.slack w C δ < W.proj w a x y) :
    W.d x (W.foot w a x) + W.proj w a x y + W.d y (W.foot w a y) ≤
      W.d x y + W.slack w C δ := by
  rw [W.left_origin] at big
  have t := W.projection_gap hh (W.power_gate hh line)
    (W.foot_origin w (a⁻¹*x)) (W.foot_origin w (a⁻¹*y))
    (by unfold slack proj at big; omega)
  have e : W.foot w 1 (a⁻¹*x) = a⁻¹ * W.foot w a x := by
    simpa only [inv_mul_cancel] using W.foot_left w a⁻¹ a x
  have f : W.foot w 1 (a⁻¹*y) = a⁻¹ * W.foot w a y := by
    simpa only [inv_mul_cancel] using W.foot_left w a⁻¹ a y
  rw [e,f,W.d_left,W.d_left,W.d_left,W.d_left] at t
  unfold slack proj
  omega

/-- A short quadrilateral with two opposite vertices on the axis
and the other two having close projections bounds the axis length. -/
theorem gates_compare {a p q u v : G} (hp : p ∈ track w a) (hq : q ∈ track w a)
    {R : ℕ} (hu : W.d p u ≤ R) (hv : W.d q v ≤ R) (e : W.d p q = W.d u v) :
    W.d p q ≤ R + W.proj w a u v + W.slack w C δ := by
  let p' := W.foot w a u
  let q' := W.foot w a v
  have cap : W.Captures (track w a) (C+4*δ+1+W.d 1 w) := by
    intro x r hr y hy
    have hx := W.gate_mul a⁻¹ hr
    have hset : ((a⁻¹*·) '' track w a) = (zpowers w : Set G) := by
      ext z
      exact ⟨by rintro ⟨p,hp,rfl⟩; exact hp,fun hz =>
        ⟨a*z,by change a⁻¹*(a*z) ∈ zpowers w; rwa [inv_mul_cancel_left],inv_mul_cancel_left ..⟩⟩
    rw [hset] at hx
    have he := W.power_gate hh line hx (show a⁻¹*y ∈ zpowers w from hy)
    rwa [W.d_left,W.d_left,W.d_left] at he
  have t := cap (W.foot_on w a u) hp
  have z := cap (W.foot_on w a v) hq
  have f := W.d_triangle p p' q'
  have j := W.d_triangle p q' q
  have k := W.d_triangle u p' q'
  have l := W.d_triangle u q' v
  rw [W.d_symm u p,W.d_symm _ p] at t
  rw [W.d_symm v q,W.d_symm v (W.foot w a v)] at z
  unfold p' q' at *
  unfold slack proj
  omega

end
end IU1077.Alphabet
