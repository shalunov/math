import IU1077CosetFoot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

theorem foot_origin (w x) : W.Closest (zpowers w) x (W.foot w 1 x) := by
  have he : track w 1 = (zpowers w : Set G) := by
    ext y
    change (1:G)⁻¹*y ∈ zpowers w ↔ y ∈ zpowers w
    rw [inv_one,one_mul]
  exact he ▸ W.foot_on w 1 x

theorem left_origin (w a x y) :
    W.proj w a x y = W.proj w 1 (a⁻¹*x) (a⁻¹*y) := by
  rw [← W.proj_left w a⁻¹ a,inv_mul_cancel]

def slack (w : G) (C δ : ℕ) := 2*(C+4*δ+1+W.d 1 w) + 2*δ
def span (w : G) (C δ : ℕ) := W.reach w C δ (W.d 1 w) + W.slack w C δ + 1

theorem length_turn {a x : G} (h : x ∈ track w a) :
    W.d x (MulAut.conj a w * x) = W.d 1 w := by
  have t : a⁻¹*x ∈ zpowers w := h
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp t
  have e : MulAut.conj a w * x = x*w := by
    rw [MulAut.conj_apply,mul_assoc a w,mul_assoc a,mul_assoc w,← hi,
      ((Commute.refl w).zpow_right i).eq,hi,← mul_assoc a,mul_inv_cancel_left]
  rw [e,W.length_translate]

include hh line

theorem projecting {a x y : G} (big : W.slack w C δ < W.proj w a x y) :
    W.d x (W.foot w a x) + W.proj w a x y ≤ W.d x y + W.slack w C δ := by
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

theorem projection_bound (a x y : G) : W.proj w a x y ≤ W.d x y + W.slack w C δ := by
  by_cases large : W.slack w C δ < W.proj w a x y
  · have := W.projecting hh line large
    omega
  omega

theorem shared_power {a b x y : G}
    (hx : x ∈ track w b) (hy : y ∈ track w b)
    (large : W.reach w C δ (W.d 1 w) < W.proj w a x y) :
    ∃ z ∈ zpowers w, z ≠ 1 ∧ Commute z (MulAut.conj (a⁻¹*b) w) := by
  rw [W.left_origin] at large
  exact W.matching_marks hh line (W.foot_origin _ _) (W.foot_origin _ _)
    (W.length_turn ((track_shift w b a⁻¹ x).mpr hx)).le
    (W.length_turn ((track_shift w b a⁻¹ y).mpr hy)).le large

end
end IU1077.Alphabet
