module

public import ExactRate

/-! Parameter choice for the explicit two-characteristic graph. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Index
open Real
open scoped Classical
variable {d m j : ℕ} {B M : ℝ}

lemma distant (hj : 0 < j) (hl : 36^2 * 9073 * M^2 < (j:ℝ))
    (hm : j^3 ≤ m) :
    M < 1 + (m:ℝ)/(36 * Real.sqrt (tests (j^4))) := by
  have ht := tests_pos (show 0 < j^4 by positivity)
  apply lt_add_of_nonneg_of_lt (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr hm)
  rw [Nat.cast_pow]
  suffices h : (M * (36 * Real.sqrt (tests (j^4))))^2 < ((j:ℝ)^3)^2 from
    lt_of_not_ge (fun he => (not_le.mpr h) (pow_le_pow_left₀ (by positivity) he 2))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_lt_mul_of_pos_right hl (show 0 < (j:ℝ)^5 by positivity),
    mul_le_mul_of_nonneg_left (test_bound hj) (show 0 ≤ M^2 * 36^2 by positivity)]

theorem fixed (hd : 0 < d) (hm : 0 < m) (hle : m ≤ d) (M : ℝ) :
    ∃ (I : Type) (_ : Finite I) (G : Graph I),
      beta G = ((2*(d+m):ℕ):ℝ)/d ∧ M < betaLin G := by
  obtain ⟨j,hj⟩ := exists_nat_gt (36^2 * 9073 * M^2)
  have h₁ : 0 < (j:ℝ) := (by positivity : 0 ≤ 36^2 * 9073 * M^2).trans_lt hj
  have h₂ : 0 < j := by exact_mod_cast h₁
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd h₂
  have hkl : j ≤ k := by unfold k; exact Nat.le_mul_of_pos_left _ hd
  let a := k^4
  let b := k^3 * (m*j)
  have ha : 0 < a := by unfold a; positivity
  have hb : b ≤ a := by
    unfold b a
    rw [show 4 = 3+1 by decide,pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
  have hu : k^3 ≤ b := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm h₂)
  obtain ⟨r,hr⟩ := size_exists (p:=2) (by decide) ha
  obtain ⟨s,hs⟩ := size_exists (p:=3) (by decide) ha
  letI : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  letI : Fintype (GaloisField 3 s) := Fintype.ofFinite _
  refine ⟨_,inferInstanceAs (Finite (PairGraph (GaloisField 2 r) (GaloisField 3 s) a b)),
    paired (GaloisField 2 r) (GaloisField 3 s) a b,?_,?_⟩
  · rw [exact_rate ha hr hs,div_eq_div_iff (by positivity) (by positivity)]
    unfold a b k
    push_cast
    ring
  · exact (distant hk (hj.trans_le (Nat.cast_le.mpr hkl)) hu).trans_le (linear_cost ha hb hr hs)
end Index

#print axioms Index.fixed
