import IU1077AxisIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

theorem length_translate (x y : G) : W.d x (x*y) = W.d 1 y := by
  simpa only [mul_one] using W.d_left x 1 y

theorem pow_gap (a : G) (i j : ℕ) :
    W.d (a^i) (a^(i+j)) = W.d 1 (a^j) := by rw [pow_add,W.length_translate]

include hh

/-- Large powers have uniformly large displacement, even after
moving the base point by an arbitrary conjugation. -/
theorem translation_at {g : G} (hg : ¬ IsOfFinOrder g) (k : ℕ) (x : G) :
    k ≤ 2 * W.d x (g^k*x) * W.width δ := by
  let f := MulAut.conj x⁻¹
  have hf : ¬ IsOfFinOrder (f g) := fun e => hg (by
    have z : IsOfFinOrder (f.symm (f g)) := f.symm.toMonoidHom.isOfFinOrder e
    rwa [MulEquiv.symm_apply_apply] at z)
  have e := W.translation hh hf k
  rw [← map_pow,show f (g^k) = x⁻¹*(g^k*x) by unfold f; rw [MulAut.conj_apply,
    inv_inv,mul_assoc],← W.d_left x 1,mul_one,mul_inv_cancel_left] at e
  exact e

theorem min_move {g : G} (hg : ¬ IsOfFinOrder g) :
    ∃ (k : ℕ) (x : G), 0 < k ∧ let a := x⁻¹*g^k*x
      12*δ+4 ≤ W.d 1 a ∧ ∀ y : G, W.d 1 a ≤ W.d y (a*y) := by
  let k := 2*(12*δ+4)*W.width δ + 1
  have ex : ∃ n, ∃ x : G, W.d x (g^k*x) = n := ⟨_,1,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  have e : W.d 1 (x⁻¹*g^k*x) = Nat.find ex := by
    rw [← W.d_left x 1,mul_one,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,hx]
  refine ⟨k,x,Nat.succ_pos _,?_⟩
  dsimp only
  rw [e]
  constructor
  · by_contra! h
    have t := W.translation_at hh hg k x
    rw [hx] at t
    exact (Nat.not_succ_le_self _) (t.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ h.le)))
  intro y
  refine Nat.find_min' ex ⟨x*y,?_⟩
  rw [← W.d_left x y,← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel_left]

theorem move_twice {a : G} (big : 12*δ+4 ≤ W.d 1 a)
    (best : ∀ y : G, W.d 1 a ≤ W.d y (a*y)) :
    2*W.d 1 a ≤ W.d 1 (a^2) + 4*δ := by
  obtain ⟨m,hp,hq⟩ := W.geodesic 1 a (W.d 1 a / 2) ((W.d 1 a+1)/2) (by omega)
  have h := hh m (a*m) a (a*a)
  rw [W.d_left,W.length_translate,W.d_symm (a*m) a,W.length_translate] at h
  have t := hh m (a*a) 1 a
  rw [W.d_symm m 1,W.d_symm (a*a) 1,W.d_symm (a*a) a,W.length_translate] at t
  have := best m
  rw [sq]; omega

end
end IU1077.Alphabet
