import IU1077AxisLength
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C : ℕ} (line : W.LinearAxis w C)

theorem inv_length (x : G) : W.d 1 x⁻¹ = W.d 1 x := by
  rw [← W.d_left x 1,mul_one,mul_inv_cancel,W.d_symm]

include line

theorem opposite_linear : W.LinearAxis w⁻¹ C := by
  intro i j
  simp only [inv_pow,W.inv_length]
  exact line _ _

theorem pos_sample (x : G) {n t : ℕ} (ht : t ≤ W.d x (x*w^n)) :
    ∃ r : G, x⁻¹*r ∈ zpowers w ∧ t ≤ W.d x r ∧ W.d x r ≤ t+W.d 1 w ∧
      W.d x r + W.d r (x*w^n) ≤ W.d x (x*w^n)+C := by
  rw [W.length_translate] at ht
  have ex : ∃ j : ℕ, t ≤ W.d 1 (w^j) := ⟨n,ht⟩
  let k := Nat.find ex
  have le : k ≤ n := Nat.find_min' ex ht
  have near : W.d 1 (w^k) ≤ t+W.d 1 w := by
    cases h : k with
    | zero => rw [pow_zero,W.d_zero.mpr rfl]; omega
    | succ i =>
      have prev : W.d 1 (w^i) < t := lt_of_not_ge (Nat.find_min ex (show i < k by omega))
      rw [pow_succ]
      exact (W.length_mul ..).trans (Nat.add_le_add prev.le le_rfl)
  refine ⟨x*w^k,?_,?_,?_,?_⟩
  · rw [inv_mul_cancel_left]; exact pow_mem (mem_zpowers _) _
  · rw [W.length_translate]; exact Nat.find_spec ex
  · rw [W.length_translate]; exact near
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [W.length_translate,W.d_left,W.pow_gap,W.length_translate]
  exact line _ _

theorem axis_sample {x y : G} (p : x ∈ zpowers w) (q : y ∈ zpowers w)
    {t : ℕ} (ht : t ≤ W.d x y) :
    ∃ r ∈ zpowers w, t ≤ W.d x r ∧ W.d x r ≤ t+W.d 1 w ∧
      W.d x r + W.d r y ≤ W.d x y + C := by
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (mul_mem (inv_mem p) q)
  have he : x * w^i = y := by rw [hi,mul_inv_cancel_left]
  subst y
  cases i with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at ht ⊢
    obtain ⟨r,hr,a⟩ := W.pos_sample line x ht
    exact ⟨r,by simpa only [mul_inv_cancel_left] using mul_mem p hr,a⟩
  | negSucc i =>
    rw [zpow_negSucc,← inv_pow] at ht ⊢
    obtain ⟨r,hr,a⟩ := W.pos_sample (W.opposite_linear line) x ht
    rw [zpowers_inv] at hr
    rw [W.inv_length] at a
    exact ⟨r,by simpa only [mul_inv_cancel_left] using mul_mem p hr,a⟩

end
end IU1077.Alphabet
