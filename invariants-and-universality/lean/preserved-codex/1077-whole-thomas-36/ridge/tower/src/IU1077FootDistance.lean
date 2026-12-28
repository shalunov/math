import IU1077LongParallel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

theorem foot_distance (a x y : G) (w : G) :
    W.d x (W.foot w a x) ≤ W.d y (W.foot w a y) + W.d x y := by
  have u := (W.foot_on w a x).2 _ (W.foot_on w a y).1
  exact (u.trans (W.d_triangle x y _)).trans (Nat.add_comm ..).le

theorem view_near {a x y z : G} {B : ℕ} (t : W.d (x*z) (y*z) ≤ B) (w : G) :
    W.d z (W.foot w (x⁻¹*a) z) ≤ W.d z (W.foot w (y⁻¹*a) z) + B := by
  have h := (W.foot_distance a (x*z) (y*z) w).trans (Nat.add_le_add le_rfl t)
  have sh (u : G) : W.d z (W.foot w (u⁻¹*a) z) = W.d (u*z) (W.foot w a (u*z)) := by
    rw [← W.d_left u z,← W.foot_left,mul_inv_cancel_left]
  rwa [sh,sh]

theorem view_proj (w a x z : G) :
    W.proj w (x⁻¹*a) 1 z = W.proj w a x (x*z) := by
  rw [← W.proj_left w x (x⁻¹*a),mul_inv_cancel_left,mul_one]

end
end IU1077.Alphabet
