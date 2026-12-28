import IU1077PowerObstructions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
include hh

/-- A torsion element cannot have a long straight double step. -/
theorem torsion_fold {g : G} (fg : IsOfFinOrder g) :
    W.d g⁻¹ g ≤ W.d 1 g + 2*δ := by
  by_contra! high
  have q := W.d_left g g⁻¹ g
  rw [mul_inv_cancel,← sq] at q
  rw [← q] at high
  have s (n : ℕ) : W.d 1 (g^n) < W.d 1 (g^(n+1)) := by
    induction n with
    | zero =>
      rw [pow_zero,pow_one,W.d_zero.mpr rfl]
      have t := W.d_triangle 1 g (g*g)
      rw [W.length_translate,← sq] at t
      omega
    | succ n ih =>
      have e := hh 1 (g^(n+1)) (g^n) (g^(n+2))
      rw [W.pow_gap g n 2,W.pow_gap g (n+1) 1,W.d_symm (g^(n+1)) (g^n),W.pow_gap,pow_one] at e
      change W.d 1 (g^(n+1)) < W.d 1 (g^(n+2))
      omega
  obtain ⟨n,hn,t⟩ := isOfFinOrder_iff_pow_eq_one.mp fg
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := s m
  rw [t,W.d_zero.mpr rfl] at this
  omega

theorem fold_at {g : G} (fg : IsOfFinOrder g) (p : G) :
    W.d (g⁻¹*p) (g*p) ≤ W.d p (g*p) + 2*δ := by
  have t := W.torsion_fold hh ((MulAut.conj p⁻¹).toMonoidHom.isOfFinOrder fg)
  change W.d (MulAut.conj p⁻¹ g)⁻¹ (MulAut.conj p⁻¹ g) ≤ W.d 1 (MulAut.conj p⁻¹ g) + 2*δ at t
  rw [← map_inv,MulAut.conj_apply,MulAut.conj_apply,inv_inv] at t
  rw [← W.d_left p (p⁻¹*g⁻¹*p),← W.d_left p 1,mul_one] at t
  simp only [mul_assoc,mul_inv_cancel_left] at t
  exact t

end
end IU1077.Alphabet
