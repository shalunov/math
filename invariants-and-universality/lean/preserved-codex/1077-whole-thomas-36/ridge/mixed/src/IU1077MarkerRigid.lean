import IU1077MarkerGeometry
import IU1077LargeMarker
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
    (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

include h hg eq hh line

omit hh line in
theorem wheel_character {n : ℕ} (hn : n ≠ 0) {a b : L.Q}
    (e : wheel w n a = wheel w n b) : b ∈ track w a := by
  have d : wheel w n 1 = wheel w n (a⁻¹*b) := by
    rw [wheel_left,← e,← wheel_left,inv_mul_cancel]
  have c : (1:L.Q)⁻¹*(a⁻¹*b) ∈ zpowers w := wheel_identifies h hg eq hn d
  rw [inv_one,one_mul] at c
  exact c

omit hh line in
theorem rigid_wheels {n : ℕ} (hn : n ≠ 0) {a b x : L.Q}
    (ne : wheel w n a ≠ wheel w n b)
    (e : wheel w n (x*a) = wheel w n a) (l : wheel w n (x*b) = wheel w n b) :
    x = 1 := by
  have u : a⁻¹*(x*a) ∈ zpowers w := wheel_character h hg eq hn e.symm
  have v : b⁻¹*(x*b) ∈ zpowers w := wheel_character h hg eq hn l.symm
  rw [eq] at u v
  by_contra z
  have nz : b⁻¹*(x*b) ≠ 1 := fun t => z (mul_right_cancel
    ((inv_mul_eq_one.mp t).symm.trans (one_mul b).symm))
  apply ne
  apply wheel_same
  change a⁻¹*b ∈ zpowers w
  rw [eq]
  apply no_cross h hg v nz
  rw [MulAut.conj_apply,show a⁻¹*b*(b⁻¹*(x*b))*(a⁻¹*b)⁻¹ = a⁻¹*(x*a) by group]
  exact u

theorem marker_control (n : ℕ)
    (hn : 2*(0+100*(metric L).span w C δ)*(metric L).width δ < n) :
    let P := spinning h hg eq hh line n 0 hn
    P.Coherent ∧ P.Flat ∧ P.AxisRigid := by
  have pos : n ≠ 0 := by omega
  refine ⟨?_,?_,?_⟩
  · intro a b e x y
    change (metric L).proj w a x y = (metric L).proj w b x y
    have m := wheel_character h hg eq pos e
    rw [proj,proj, (metric L).foot_same w m, (metric L).foot_same w m]
  · intro a b y e ne
    have by' : b ∈ track w a := wheel_character h hg eq pos e
    have diff : a ∉ track w y := fun k => ne (wheel_same w n k).symm
    exact (separated_tracks h hg eq hh line diff (based_track _ _) by').trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  intro a b x ne e k
  exact rigid_wheels h hg eq pos ne e k

end
end IU1077.Cap.Filling
