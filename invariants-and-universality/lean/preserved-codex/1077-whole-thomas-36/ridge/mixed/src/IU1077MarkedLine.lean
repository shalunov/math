import IU1077RidgeReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M : ℕ} (P : Spin G K)

def jump (f : ℤ → G) (i : ℤ) := P.d (f i) (f i) (f (i+1))

/-- Markers on an integer line. The projection at each marker sees
one large jump. Every other axis sees a small step. -/
structure Marked (M : ℕ) (f : ℤ → G) : Prop where
  size : P.e ≤ M
  move : ∀ i : ℤ, P.R (f i) ≠ P.R (f (i+1))
  large : ∀ i : ℤ, 100*M < P.jump f i
  small : ∀ i : ℤ, ∀ a, P.R (f i) ≠ P.R a → P.d a (f i) (f (i+1)) ≤ M

variable {f : ℤ → G} (u : P.Marked M f)

theorem mark_shift (a : G) (f : ℤ → G) (i : ℤ) :
    P.jump (fun j => a*f j) i = P.jump f i := P.left .. 

include u
theorem moved_marks (a : G) : P.Marked M (fun j => a*f j) where
  size := u.size
  move i := fun e => u.move i ((P.spin_left ..).mp e)
  large i := by rw [P.mark_shift]; exact u.large i
  small i b n := by
    rw [← P.left a⁻¹ b,inv_mul_cancel_left,inv_mul_cancel_left]
    apply u.small
    intro e
    have z := (P.spin_left _ _ a).mpr e
    rw [mul_inv_cancel_left] at z
    exact n z

theorem past_next {x : G} {i : ℤ} (h : 5*M < P.d (f (i+1)) (f (i+1)) x) :
    P.d (f i) (f (i+1)) x ≤ M ∧ 5*M < P.d (f i) (f i) x := by
  have z := u.size
  have g := u.small i (f (i+1)) (u.move i)
  have t := P.tri (f (i+1)) (f (i+1)) (f i) x
  rw [P.sym _ (f (i+1)) (f i),P.sym _ (f i) x] at t
  have k := P.apart (u.move i).symm x (by omega)
  rw [P.sym] at k
  have q := P.tri (f i) (f i) x (f (i+1))
  rw [P.sym _ x (f (i+1))] at q
  have r := u.large i
  unfold jump at r
  exact ⟨by omega,by omega⟩

end
end IU1077.Spin
