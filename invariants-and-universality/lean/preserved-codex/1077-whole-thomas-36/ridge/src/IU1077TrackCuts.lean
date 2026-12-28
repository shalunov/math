import IU1077CentralLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

def CloseTo (w : G) (C δ : ℕ) (a x : G) :=
  ∃ z ∈ track w a, W.d x z ≤ 2*W.span w C δ

def Bridge (w : G) (C δ : ℕ) (x y : G) :=
  ∃ a, W.CloseTo w C δ a x ∧ W.CloseTo w C δ a y

theorem close_self (w : G) (C δ : ℕ) (x : G) : W.CloseTo w C δ x x :=
  ⟨x,based_track _ _,by rw [W.d_zero.mpr rfl]; omega⟩

theorem bridge_self (w : G) (C δ : ℕ) (x : G) : W.Bridge w C δ x x :=
  ⟨x,W.close_self ..,W.close_self ..⟩

theorem close_shift {a x : G} (p : W.CloseTo w C δ a x) (r : G) :
    W.CloseTo w C δ (r*a) (r*x) := by
  obtain ⟨y,hy,m⟩ := p
  exact ⟨_,(track_shift w _ _ _).mpr hy,by rwa [W.d_left]⟩

theorem bridge_shift {x y : G} (p : W.Bridge w C δ x y) (r : G) :
    W.Bridge w C δ (r*x) (r*y) := by
  obtain ⟨a,h,k⟩ := p
  exact ⟨_,W.close_shift h r,W.close_shift k r⟩

theorem cut_below : W.slack w C δ + 2*δ + 1 ≤ 2*W.span w C δ := by
  unfold span slack
  omega

include hh line

/-- A side with large projection has a strictly interior point
close to that axis, in the original word metric. -/
theorem side_cut {x y a : G} (big : 3*W.span w C δ < W.proj w a x y) :
    ∃ u, W.CloseTo w C δ a u ∧ W.d x u + W.d u y = W.d x y ∧
      W.d x u < W.d x y ∧ W.d u y < W.d x y := by
  have bb := W.cut_below (w := w) (C := C) (δ := δ)
  have l := W.long_track hh line (show W.slack w C δ < W.proj w a x y by omega)
  let v := W.foot w a x
  have t := W.d_triangle v (W.foot w a y) y
  rw [W.d_symm (W.foot w a y) y] at t
  change W.d v y ≤ W.proj w a x y + W.d y (W.foot w a y) at t
  change W.d x v + _ + _ ≤ _ at l
  obtain ⟨u,h₁,h₂⟩ := W.geodesic x y (W.d x v+1) (W.d x y - (W.d x v+1)) (by omega)
  have j := hh u v x y
  rw [W.d_symm u x,W.d_symm v x] at j
  exact ⟨u,⟨v,(W.foot_on ..).1,by omega⟩,by omega,by omega,by omega⟩

end
end IU1077.Alphabet
