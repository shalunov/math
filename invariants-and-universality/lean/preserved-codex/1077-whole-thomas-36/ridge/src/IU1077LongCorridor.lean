import IU1077AscentReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

include hh
/-- Geodesic segments with endpoints displaced by at most R.
In the central portion the longitudinal error depends only on δ. -/
theorem corridor {x y a b z : G} {R : ℕ} (ha : W.d x a ≤ R) (hb : W.d y b ≤ R)
    (h : W.d a z + W.d z b = W.d a b) (u : 2*R ≤ W.d a z) (v : 2*R ≤ W.d z b) :
    W.d x z + W.d z y ≤ W.d x y + 4*δ := by
  have p := hh x z a y
  have q := hh z y a b
  rw [W.d_symm z a] at p q
  rw [W.d_symm y a] at q
  have s := W.d_triangle a x y
  rw [W.d_symm a x] at s
  have t := W.d_triangle z b y
  rw [W.d_symm b y] at t
  have w := W.d_triangle a y b
  have e : W.d x z + W.d a y ≤ W.d x y + W.d a z + 2*δ :=
    p.trans (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have f : W.d z y + W.d a b ≤ W.d z b + W.d a y + 2*δ :=
    q.trans (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  omega

theorem terrain {x y p q : G} (hp : W.d x p + W.d p y ≤ W.d x y + 4*δ)
    (hq : W.d x q + W.d q y ≤ W.d x y + 4*δ) {k : ℕ}
    (h : W.d x p ≤ W.d x q + k) (g : W.d x q ≤ W.d x p + k) :
    W.d p q ≤ k + 6*δ := by
  have e := hh p q x y
  rw [W.d_symm p x,W.d_symm q x] at e
  omega

end
end IU1077.Alphabet
