import IU1077BrokenAxis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

def LinearAxis (w : G) (C : ℕ) :=
  ∀ m n : ℕ, W.d 1 (w^m) + W.d 1 (w^n) ≤ W.d 1 (w^(m+n)) + C

theorem power_lipschitz (w : G) {i j k : ℕ} (h₁ : i ≤ j+k) (h₂ : j ≤ i+k) :
    W.d (w^i) (w^j) ≤ k*W.d 1 w := by
  have aux (m n : ℕ) (a : m ≤ n) (b : n ≤ m+k) : W.d (w^m) (w^n) ≤ k*W.d 1 w := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [W.pow_gap]
    exact (W.length_pow ..).trans (Nat.mul_le_mul_right _ (by omega))
  rcases le_total i j with e|e
  · exact aux i j e h₂
  rw [W.d_symm]
  exact aux j i e h₁

theorem near_multiple (w x : G) (k i p : ℕ) (a : i ≤ k*p+k) (b : k*p ≤ i+k) :
    let v := x⁻¹*w^k*x
    W.d 1 (w^i) ≤ W.d 1 (v^p) + (k*W.d 1 w + 2*W.d 1 x) ∧
    W.d 1 (v^p) ≤ W.d 1 (w^i) + (k*W.d 1 w + 2*W.d 1 x) := by
  have l := W.power_lipschitz w a b
  have t := W.d_triangle 1 (w^i) (w^(k*p))
  have u := W.d_triangle 1 (w^(k*p)) (w^i)
  rw [W.d_symm (w^(k*p))] at u
  have s := W.d_triangle x 1 (w^(k*p)*x)
  rw [W.d_symm x 1] at s
  have r := W.d_triangle 1 (w^(k*p)) (w^(k*p)*x)
  have q := W.d_triangle 1 (w^(k*p)*x) (w^(k*p))
  rw [W.d_symm (w^(k*p)*x)] at q
  rw [W.length_translate] at r q
  have e := W.d_triangle 1 x (w^(k*p)*x)
  have he : (x⁻¹*w^k*x)^p = x⁻¹*w^(k*p)*x := by
    rw [pow_mul]
    simpa only [MulAut.conj_apply,inv_inv] using (map_pow (MulAut.conj x⁻¹) (w^k) p).symm
  dsimp only
  rw [he,← W.d_left x 1 (x⁻¹*w^(k*p)*x),mul_one,← mul_assoc,mul_inv_cancel_left]
  omega

include hh
theorem linear_axis {w : G} (hw : ¬ IsOfFinOrder w) : ∃ C, W.LinearAxis w C := by
  obtain ⟨k,x,hk,big,best⟩ := W.min_move hh hw
  let B := k*W.d 1 w + 2*W.d 1 x
  refine ⟨5*B+8*δ,fun m n => ?_⟩
  let F (i : ℕ) := k*(i/k)
  have ap (i) : F i ≤ i ∧ i ≤ F i + k := by
    unfold F
    have l := Nat.mod_add_div i k
    have g := Nat.mod_lt i hk
    omega
  have p := W.near_multiple w x k m (m/k) (ap m).2 (by have := (ap m).1; unfold F at this; omega)
  have q := W.near_multiple w x k n (n/k) (ap n).2 (by have := (ap n).1; unfold F at this; omega)
  have a := W.near_multiple w x k (F m+F n) (m/k+n/k) (by unfold F; rw [Nat.mul_add]; omega)
    (by unfold F; rw [Nat.mul_add]; omega)
  have b := W.no_backtrack hh big best (m/k) (n/k)
  have := ap m; have := ap n
  have t := W.power_lipschitz w (i := m+n) (j := F m+F n) (k := 2*k) (by omega) (by omega)
  rw [Nat.mul_assoc] at t
  have e := W.d_triangle 1 (w^(m+n)) (w^(F m+F n))
  dsimp only at p q a
  unfold B
  omega

end
end IU1077.Alphabet
