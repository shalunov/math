module

public import Reading
public import Mathlib.Algebra.Order.Ring.Pow

/-!
A finite polynomial sample with separated values. The argument uses
strict diagonal dominance over the rationals. The exponent of the
side length in the resulting count uses only the number of source
variables, even when the target dimension and degree are large.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {I : Type} [Fintype I] {d h k L n M : ℕ}

theorem dominant {a : I → I → ℚ} {u v : ℚ} (pos : 0 ≤ u)
    (diag : ∀ i, a i i = v) (bound : ∀ i j, i ≠ j → |a i j| ≤ u)
    (large : Fintype.card I * u < v) : LinearIndependent ℚ a := by
  rw [Fintype.linearIndependent_iff]
  intro g zero j
  by_contra z
  obtain ⟨i,_,mx⟩ := Finset.univ.exists_max_image (fun i => |g i|)
    ⟨j,Finset.mem_univ _⟩
  have p := (abs_pos.mpr z).trans_le (mx j (Finset.mem_univ _))
  have e : ∑ l, g l * a l i = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun zero i
  let s := Finset.univ.erase i
  have f : ∑ l ∈ s, g l * a l i = -(g i*v) := by
    rw [show s = _ from rfl,Finset.sum_erase_eq_sub (Finset.mem_univ _),e,diag,zero_sub]
  have b : |∑ l ∈ s, g l*a l i| ≤ (s.card : ℚ) * (|g i| * u) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ ?_
    intro l hl
    rw [abs_mul]
    exact mul_le_mul (mx l (Finset.mem_univ _)) (bound l i (Finset.mem_erase.mp hl).1)
      (abs_nonneg _) p.le
  have c : 0 ≤ v := le_trans (mul_nonneg (Nat.cast_nonneg _) pos) large.le
  rw [f,abs_neg,abs_mul,abs_of_nonneg c] at b
  have le : (s.card : ℚ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have t := mul_le_mul_of_nonneg_right le (mul_nonneg p.le pos)
  rw [mul_left_comm (Fintype.card I : ℚ)] at t
  exact (not_lt_of_ge (b.trans t)) (mul_lt_mul_of_pos_left large p)

/-- The loss per degree is 1/M. Each block of M powers gains a factor
two, so a linear number of blocks suffices against a polynomial count. -/
theorem amplify (hm : 2 ≤ M) (small : Fintype.card I < 2^n) :
    (Fintype.card I : ℚ) * ((M:ℚ)-1)^(M*n) < (M:ℚ)^(M*n) := by
  have t : 2 ≤ (M:ℚ) := by exact_mod_cast hm
  have p : 0 < (M:ℚ)-1 := by linarith
  have v : (2:ℚ) ≤ ((M:ℚ)/((M:ℚ)-1))^M := by
    have lo : 0 ≤ ((M:ℚ)-1)⁻¹ := inv_nonneg.mpr p.le
    rw [show (M:ℚ)/((M:ℚ)-1) = 1 + ((M:ℚ)-1)⁻¹ by field_simp; ring]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ ((M:ℚ)-1)⁻¹) M)
    have a := mul_le_mul_of_nonneg_right (show (M:ℚ)-1 ≤ M by linarith) lo
    rw [mul_inv_cancel₀ p.ne'] at a
    linarith
  have q := (show (Fintype.card I : ℚ) < 2^n by exact_mod_cast small).trans_le
    (pow_le_pow_left₀ (by decide) v n)
  rw [← pow_mul,div_pow] at q
  exact (lt_div_iff₀ (pow_pos p _)).mp q

def distance (f : I → Fin d → ℚ) (i j : I) :=
  ∑ t, (f i t - f j t)^2

omit [Fintype I] in
theorem distance_top (f : I → Fin d → ℚ) (a : ℕ)
    (u : ∀ i j t, |f i t - f j t| ≤ a) (i j) :
    distance f i j ≤ (d:ℚ) * (a:ℚ)^2 := by
  unfold distance
  have r (t) (_ : t ∈ Finset.univ) : (f i t - f j t)^2 ≤ (a:ℚ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (u _ _ _) _
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ r

omit [Fintype I] in
theorem distance_low (f : I → Fin d → ℚ) {i j : I} (u : ∃ t, 1 ≤ |f i t - f j t|) :
    1 ≤ distance f i j := by
  obtain ⟨t,a⟩ := u
  have b : 1 ≤ (f i t - f j t)^2 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (by decide : (0:ℚ) ≤ 1) a 2
  exact b.trans (Finset.single_le_sum (f := fun t => (f i t - f j t)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem sample (v : I → Vec h) (f : I → Fin d → ℚ) (p : ∀ t, Degree v k (fun i => f i t))
    (sep : ∀ i j, i ≠ j → ∃ t, 1 ≤ |f i t - f j t|)
    (a : ℕ) (u : ∀ i j t, |f i t - f j t| ≤ a)
    (small : Fintype.card I < 2^n) :
    Fintype.card I ≤ (k*2*((d*a^2+2)*n)+1)^h := by
  let M := d*a^2+2
  let r (i j) := ((M : ℚ) - distance f i j)^(M*n)
  have reg (i) : Degree v (k*2*(M*n)) (r i) := by
    have w : Degree v (k*2) (distance f i) :=
      Degree.sum Finset.univ (fun t j => (f i t-f j t)^2)
        (fun t _ => ((Degree.const _).sub (p t)).pow 2)
    exact ((Degree.const _).sub w).pow _
  have hm : 2 ≤ M := Nat.le_add_left _ _
  have top : (d:ℚ)*(a:ℚ)^2 ≤ (M:ℚ) := by exact_mod_cast (Nat.le_add_right (d*a^2) 2)
  have pm : 2 ≤ (M:ℚ) := by exact_mod_cast hm
  refine Degree.rank reg (dominant (u := ((M:ℚ)-1)^(M*n)) (v := (M:ℚ)^(M*n))
    (pow_nonneg (by linarith) _) ?_ ?_ (amplify hm small))
  · intro i
    simp [r,distance]
  intro i j ne
  have t := (distance_top f a u i j).trans top
  have l := distance_low f (sep i j ne)
  unfold r
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr t) _)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr t) (by linarith) _

end Weiss.Box
