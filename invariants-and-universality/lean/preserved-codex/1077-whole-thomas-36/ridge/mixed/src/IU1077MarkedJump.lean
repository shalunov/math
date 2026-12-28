import IU1077MarkedRail
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

theorem long_shift {k : ℤ} (nz : k ≠ 0) (i : ℤ) :
    A.D*m ≤ 2*W.d (A.f i) (t^k*A.f i) := by
  rw [← A.seq.periodic]
  rcases lt_or_gt_of_ne nz with l|l
  · have h : (m:ℤ) ≤ -(k*m) := by
      rw [← neg_mul]
      exact le_mul_of_one_le_left (by omega) (by omega)
    have g := A.drift (i + k*m) (-(k*m)).toNat
    rw [show i+k*m+↑(-(k*m)).toNat = i by omega] at g
    rw [W.d_symm]
    exact (Nat.mul_le_mul_left A.D (by omega : m ≤ (-(k*m)).toNat)).trans g
  have h : (m:ℤ) ≤ k*m := le_mul_of_one_le_left (by omega) (by omega)
  have g := A.drift i (k*m).toNat
  rw [show (↑(k*m).toNat:ℤ) = k*m by omega] at g
  exact (Nat.mul_le_mul_left A.D (by omega : m ≤ (k*m).toNat)).trans g

theorem jump_lower {a r : G} (hr : r ∈ Alphabet.wheel t 1 a) (ne : r ≠ 1) (x : G) :
    A.D*m ≤ 2*A.lens a x (r*x) := by
  rw [lens,A.post_jump hr]
  obtain ⟨k,e⟩ := mem_zpowers_iff.mp hr
  have nz : k ≠ 0 := fun z => ne (by rw [← e,z,zpow_zero])
  rw [← e,pow_one,← map_zpow,MulAut.conj_apply,post,mul_assoc (a*t^k),inv_mul_cancel_left,
    mul_assoc,W.d_left]
  exact A.long_shift nz _

variable (hh : W.FourPoint δ)
include hh

theorem long_gap {a x y : G} (big : 12*A.D < A.lens a x y) :
    W.d x (A.post a x) + A.lens a x y + W.d y (A.post a y) ≤ W.d x y + 12*A.D := by
  have p := A.post_gate a x (A.post_mem a y)
  have q := A.post_gate a y (A.post_mem a x)
  have k := hh x (A.post a y) y (A.post a x)
  rw [W.d_symm (A.post a y) (A.post a x)] at q k
  rw [W.d_symm (A.post a y) y] at k
  unfold lens at *
  have := A.margin
  omega

theorem lens_bound (a x y : G) : A.lens a x y ≤ W.d x y + 12*A.D := by
  by_cases big : 12*A.D < A.lens a x y
  · have := A.long_gap hh big
    omega
  omega

end
end IU1077.Spin.Marking
