module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binary determinants and prescribed inverse entries

Theorem 1.3 (label range) of *Binary determinants, exact denominators,
and hypergraphs of positive discrepancy*, revision bf178f38ab6d8f719899a89f471b118d1179dd30.

The construction pairs a doubled conference matrix with a product of
symmetric Paley matrices. Entire zero blocks accommodate the shift.
The equation x = (G + 1)y changes the radix to 1 + (q−1)b/2.
Signed digits suffice for both requested endpoints.

The final declarations are BinaryRange.finite_range and BinaryRange.theorem1_3.
-/

/-!
# Symmetric Hadamard orders

A symmetrized Paley matrix has finite entries χ(x+y) with a 1 at y = -x.
It has a constant border of ones and corner -1. We use fields of order
3^(2r+1), so χ(-1) = -1. Kronecker products combine these orders.
-/

namespace BinaryRange

open Matrix
open scoped Kronecker

/-- An integral symmetric sign matrix with squared weight equal to its order. -/
def Had (b : ℕ) : Prop :=
  ∃ H : Matrix (Fin b) (Fin b) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    H.transpose = H ∧ H * H = (b : ℤ) • (1 : Matrix (Fin b) (Fin b) ℤ)

namespace Had

theorem of_card {I : Type*} [Fintype I] [DecidableEq I] {b : ℕ}
    (card : Fintype.card I = b) (H : Matrix I I ℤ)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (ht : Hᵀ = H) (hh : H * H = (b : ℤ) • (1 : Matrix I I ℤ)) : Had b := by
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨H.submatrix e e, fun i j => hs (e i) (e j), ?_, ?_⟩
  · rw [transpose_submatrix, ht]
  · rw [submatrix_mul_equiv, hh]
    change (b : ℤ) • (1 : Matrix I I ℤ).submatrix e e = _
    rw [submatrix_one_equiv]

theorem one : Had 1 := by
  refine ⟨1, ?_, by simp, by simp⟩
  intro i j
  left
  rw [one_apply, ite_eq_left (Subsingleton.elim i j)]

theorem two : Had 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℤ := of fun i j => if i = 1 ∧ j = 1 then -1 else 1
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i j
    simp only [H, of_apply]
    split <;> simp
  · ext i j
    simp [H, and_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, mul_apply, one_apply, Fin.sum_univ_two]

theorem mul {a b : ℕ} (ha : Had a) (hb : Had b) : Had (a * b) := by
  obtain ⟨A, asg, atp, asq⟩ := ha
  obtain ⟨B, bsg, btp, bsq⟩ := hb
  apply of_card (by simp) (A ⊗ₖ B)
  · rintro ⟨i, j⟩ ⟨k, l⟩
    rw [kronecker_apply]
    rcases asg i k with h|h <;> rcases bsg j l with g|g <;> simp [h, g]
  · change Aᵀ ⊗ₖ Bᵀ = A ⊗ₖ B
    rw [atp, btp]
  · rw [← mul_kronecker_mul, asq, bsq, smul_kronecker, kronecker_smul,
        one_kronecker_one, smul_smul, Nat.cast_mul]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At z = -y the permutation takes value 1, accounting for the extra unit. -/
private theorem correlation (hc : ringChar F ≠ 2) {x y : F} (h : x ≠ y) :
    ∑ z : F, quadraticChar F (z+x) * quadraticChar F (z+y) = -1 := by
  let e : F ≃ F := (Equiv.addRight y).trans
    ((Equiv.divLeft₀ (x-y) (sub_ne_zero.mpr h)).trans (Equiv.addLeft 1))
  have he (z : F) : quadraticChar F (e z) =
      quadraticChar F (z+x) * quadraticChar F (z+y) + if z = -y then 1 else 0 := by
    change quadraticChar F (1 + (x-y)/(z+y)) = _
    by_cases hz : z = -y
    · simp [hz]
    rw [ite_eq_right hz, add_zero]
    have hn : z+y ≠ 0 := mt (add_eq_zero_iff_eq_neg.mp) hz
    have hid : (1 + (x-y)/(z+y)) * (z+y) = z+x := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hn]
      ring
    have hv := congrArg (quadraticChar F) hid
    rw [map_mul] at hv
    rw [← hv, mul_assoc, ← pow_two, quadraticChar_sq_one hn, mul_one]
  have hs := (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  exact eq_neg_of_add_eq_zero_left hs

private def core (x z : F) : ℤ := quadraticChar F (z+x) + if z = -x then 1 else 0

private theorem core_sum (hc : ringChar F ≠ 2) (x : F) : ∑ z : F, core x z = 1 := by
  have hs : ∑ z : F, quadraticChar F (z+x) = 0 :=
    (Equiv.sum_comp (Equiv.addRight x) (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  simp only [core, Finset.sum_add_distrib, hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]

private theorem core_dot (hc : ringChar F ≠ 2) (hm : quadraticChar F (-1) = -1)
    {x y : F} (h : x ≠ y) : ∑ z : F, core x z * core y z = -1 := by
  have hv (z : F) : core x z * core y z =
      quadraticChar F (z+x) * quadraticChar F (z+y) +
      (if z = -x then quadraticChar F (y-x) else 0) +
      (if z = -y then quadraticChar F (x-y) else 0) := by
    by_cases hx : z = -x
    · simp [core, hx, h, sub_eq_neg_add]
    by_cases hy : z = -y
    · simp [core, hy, h.symm, sub_eq_neg_add]
    simp [core, hx, hy]
  have hh : quadraticChar F (y-x) = -quadraticChar F (x-y) := by
    rw [show y-x = (-1)*(x-y) by ring, map_mul, hm, neg_one_mul]
  simp only [hv, Finset.sum_add_distrib, correlation hc h, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hh]
  ring

private def paleyMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  of fun i j => match i, j with
    | none, none => -1
    | some x, some y => core x y
    | _, _ => 1

private theorem paley_sign (i j : Option F) :
    paleyMatrix F i j = 1 ∨ paleyMatrix F i j = -1 := by
  match i, j with
  | none, none => exact Or.inr rfl
  | some _, none => exact Or.inl rfl
  | none, some _ => exact Or.inl rfl
  | some x, some y =>
    change core x y = 1 ∨ core x y = -1
    by_cases h : y = -x
    · simp [core, h]
    simpa only [core, ite_eq_right h, add_zero] using
      quadraticChar_dichotomy (show y+x ≠ 0 from mt add_eq_zero_iff_eq_neg.mp h)

private theorem paley_symm (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (paleyMatrix F)ᵀ = paleyMatrix F := by
  ext i j
  cases i with
  | none => cases j <;> rfl
  | some x =>
    cases j with
    | none => rfl
    | some y =>
      change core y x = core x y
      simp only [core, ← add_eq_zero_iff_eq_neg, add_comm x y]

private theorem paley_sq (hc : ringChar F ≠ 2) (hm : quadraticChar F (-1) = -1) :
    paleyMatrix F * paleyMatrix F =
      (↑(Fintype.card (Option F)) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  conv_lhs => rhs; rw [← paley_symm F]
  ext i j
  rw [mul_apply, Matrix.smul_apply, one_apply]
  simp only [transpose_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    have hs (k : Option F) : paleyMatrix F i k * paleyMatrix F i k = 1 := by
      rcases paley_sign i k with hg|hg <;> simp [hg]
    simp [hs]
  rw [ite_eq_right h, mul_zero, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some y => simp [paleyMatrix, core_sum hc]
  | some x =>
    cases j with
    | none => simp [paleyMatrix, core_sum hc]
    | some y =>
      have hxy : x ≠ y := fun e => h (congrArg some e)
      simp [paleyMatrix, core_dot hc hm hxy]

theorem of_field (hc : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    Had (Fintype.card F + 1) := by
  have hm : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr h3
  rw [← Fintype.card_option]
  exact of_card rfl (paleyMatrix F) paley_sign (paley_symm F) (paley_sq hc hm)

end Paley

/-- Symmetric Hadamard matrices at odd powers of three plus one. -/
theorem paley (r : ℕ) : Had (3^(2*r+1)+1) := by
  classical
  let F := GaloisField 3 (2*r+1)
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 3^(2*r+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2*r+1) (Nat.succ_ne_zero _)
  rw [← card]
  apply of_field
  · rw [ringChar.eq F 3]
    decide
  · rw [card]
    clear card
    induction r with
    | zero => decide
    | succ r ih =>
      rw [show 2*(r+1)+1 = (2*r+1)+2 by omega, pow_add, Nat.mul_mod, ih]
      decide

end Had
end BinaryRange

/-!
# Approximating orders by products of Paley factors

At scale `r`, replace two copies of the order `3^(2*r+3)+1` by its neighbors.
This increases the logarithm by a quantity comparable to `9^(-r)`. Twenty
independent choices per scale suffice. The logarithm of the baseline cost
through scale `r` grows only quadratically in `r`.
-/

namespace BinaryRange

open Real Filter

private lemma hadPow {a : ℕ} (h : Had a) (k : ℕ) : Had (a ^ k) := by
  induction k with
  | zero => simpa using Had.one
  | succ k ih => simpa [pow_succ] using Had.mul ih h

private lemma logGap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (log x - log y) ∧ y * (log x - log y) ≤ x - y := by
  have l := log_le_sub_one_of_pos (div_pos hy hx)
  have u := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at l
  rw [log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at u
  constructor <;> linarith

private lemma stepBounds (r : ℕ) :
    ∃ c d : ℕ, Had c ∧ Had d ∧ 0 < (c : ℝ) ∧ 0 < (d : ℝ) ∧
      1 / (6 * 9^r : ℝ) ≤ log c - log d ∧ log c - log d ≤ 3 / (9 : ℝ)^(r+1) ∧
      log d ≤ 54 + 16 * (r : ℝ) := by
  let a := fun j : ℕ => 3^(2*j+1) + 1
  let c := a r * a (r+2)
  let d := a (r+1) * a (r+1)
  have hc : 0 < (c : ℝ) := by unfold c a; positivity
  have hd : 0 < (d : ℝ) := by unfold d a; positivity
  refine ⟨c, d, Had.mul (Had.paley r) (Had.paley (r+2)),
    Had.mul (Had.paley (r+1)) (Had.paley (r+1)), hc, hd, ?_⟩
  let t : ℝ := 9^r
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht' : 0 < t := by linarith
  have ha (j : ℕ) : (a j : ℝ) = 3 * 9^j + 1 := by
    unfold a
    push_cast
    rw [pow_add, pow_mul]
    ring
  have hC : (c : ℝ) = (3*t+1)*(243*t+1) := by
    unfold c t
    rw [Nat.cast_mul, ha, ha, pow_add]
    ring
  have hD : (d : ℝ) = (27*t+1)^2 := by
    unfold d t
    rw [Nat.cast_mul, ha, pow_succ]
    ring
  obtain ⟨hl, hu⟩ := logGap hc hd
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hc
    refine le_trans ?_ hl
    change (c : ℝ) * (1 / (6*t)) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), hC, hD]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) ht]
  · apply le_of_mul_le_mul_left _ hd
    refine le_trans hu ?_
    rw [pow_succ, ← mul_div_assoc, le_div_iff₀ (by positivity), hC, hD]
    change _ * (t * 9) ≤ _
    nlinarith
  · have h : 27*t+1 ≤ 28*t := by linarith
    rw [hD, log_pow]
    have l := log_le_log (by positivity) h
    rw [log_mul (by norm_num) ht'.ne', show t = 9^r from rfl, log_pow] at l
    push_cast
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 28),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9), Nat.cast_nonneg (α := ℝ) r]

/-- From the previous scale's error, choose how many pairs to replace. -/
private lemma steps (r : ℕ) {z δ : ℝ} (hz : 0 ≤ z) (hZ : z ≤ 3 / (9 : ℝ)^r)
    (hδ : 1 / (6 * 9^r : ℝ) ≤ δ) :
    ∃ j : ℕ, j ≤ 20 ∧ (j : ℝ) * δ ≤ z ∧ z ≤ (j : ℝ) * δ + δ := by
  have hδ' : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h : z / δ ≤ 20 := by
    rw [div_le_iff₀ hδ']
    refine hZ.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 20)))
    field_simp
    norm_num
  have hlo := Nat.floor_le (div_nonneg hz hδ'.le)
  refine ⟨⌊z / δ⌋₊, by exact_mod_cast (hlo.trans h), (le_div_iff₀ hδ').mp hlo, ?_⟩
  simpa [add_mul] using ((div_lt_iff₀ hδ').mp (Nat.lt_floor_add_one (z / δ))).le

private lemma logApprox (r : ℕ) (x : ℝ) (hx : 1100 * (r : ℝ)^2 ≤ x) :
    ∃ b : ℕ, Had b ∧ 0 < (b : ℝ) ∧ log b ≤ x ∧ x - log b ≤ 3 / (9 : ℝ)^r := by
  induction r generalizing x with
  | zero =>
    norm_num at hx
    obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (one_le_exp_iff.mpr hx) (by norm_num : (1:ℝ) < 2)
    refine ⟨2^k, hadPow Had.two _, by positivity, ?_⟩
    push_cast
    have l := log_le_log (by positivity) lo
    have u := log_le_log (by positivity) hi.le
    rw [log_exp] at l
    rw [log_exp, pow_succ, log_mul (by positivity) (by norm_num)] at u
    refine ⟨l, ?_⟩
    norm_num
    rw [log_pow] at u
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  | succ r ih =>
    obtain ⟨c, d, hc, hd, hc', hd', hδ, hΔ, hD⟩ := stepBounds r
    have h : 1100 * (r : ℝ)^2 ≤ x - 20 * log d := by
      push_cast at hx
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    obtain ⟨a, ha, ha', hl, hu⟩ := ih _ h
    obtain ⟨j, hj, h1, h2⟩ := steps r (sub_nonneg.mpr hl) hu hδ
    refine ⟨a * (c^j * d^(20-j)), Had.mul ha (Had.mul (hadPow hc _) (hadPow hd _)),
      by push_cast; positivity, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul ha'.ne' (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub hj]
    push_cast
    constructor <;> linarith

private lemma numScales {B : ℝ} (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∃ r : ℕ, X^B ≤ (9:ℝ)^r ∧ 1100 * (r:ℝ)^2 ≤ X/4 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).def
    (show 0 < 1 / (4400 * (B+1)^2) by positivity)
  filter_upwards [ht, eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1]
    with X hX hpos hl
  let r := ⌈B * log X⌉₊
  refine ⟨r, ?_, ?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hpos, log_pow]
    have h9 : (1:ℝ) ≤ log 9 := (le_log_iff_exp_le (by norm_num)).mpr
      (by linarith [exp_one_lt_three])
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg r) h9)
  · have h : (r : ℝ) ≤ (B+1) * log X := by
      have h' : 0 ≤ B * log X := mul_nonneg hB.le (by linarith)
      unfold r
      linarith [Nat.ceil_lt_add_one h']
    rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hpos.le, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)] at hX
    have hh := mul_self_le_mul_self (Nat.cast_nonneg _) h
    linarith

private lemma dyadic {x : ℝ} (hx : 2 ≤ x) :
    ∃ q : ℕ, (∃ r : ℕ, q = 2^(r+1)) ∧ x / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x := by
  obtain ⟨r, lo, hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ x/2) (by norm_num : (1:ℝ) < 2)
  refine ⟨2^(r+1), ⟨r, rfl⟩, ?_⟩
  push_cast
  refine ⟨hi.le, ?_⟩
  rw [pow_succ]
  linarith

private lemma sizeOfLog {n y L : ℝ} (hn : 0 < n) (hy : 0 < y) (hL : 10 ≤ L)
    (lo : 2/L ≤ log n - log y) (hi : log n - log y ≤ 5/L) :
    n/2 ≤ y ∧ y ≤ n ∧ n/L ≤ n - y ∧ n - y ≤ 10*n/L := by
  have hL' : 0 < L := by linarith
  obtain ⟨hl, hu⟩ := logGap hn hy
  have h1 : (n - y) * L ≤ 5 * n := by
    rw [← le_div_iff₀ hL', mul_comm, mul_div_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hi hn.le)
  have h2 : 2 * y ≤ (n - y) * L := by
    rw [← div_le_iff₀ hL', mul_comm, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left lo hy.le).trans hu
  have h3 : n/2 ≤ y := by nlinarith [mul_le_mul_of_nonneg_left hL hn.le]
  rw [div_le_iff₀ hL', le_div_iff₀ hL']
  have h4 : 0 ≤ n - y := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (n-y)*L) hL'
  exact ⟨h3, by linarith, by linarith, by linarith⟩

private lemma factorSizes {n q b : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hq : √n / 2 ≤ q) (hQ : q ≤ √n) (lo : n/2 ≤ 2*q*b) (hi : 2*q*b ≤ n) :
    √n/4 ≤ b ∧ b ≤ √n := by
  have hs := sq_sqrt hn.le
  have hp := sqrt_pos_of_pos hn
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_right hQ hb.le]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_right hq hb.le]

/-- Choose the two factors with space for auxiliary rows. -/
theorem eventual_sizes (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∃ q b : ℕ,
      (∃ r : ℕ, q = 2^(r+1)) ∧ Had b ∧ Even b ∧
      Real.sqrt n / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt n ∧
      Real.sqrt n / 4 ≤ (b : ℝ) ∧ (b : ℝ) ≤ Real.sqrt n ∧
      (n : ℝ) / (Real.log n) ^ (A+2) ≤ (n : ℝ) - 2 * (q : ℝ) * (b : ℝ) ∧
      (n : ℝ) - 2 * (q : ℝ) * (b : ℝ) ≤ 10 * (n : ℝ) / (Real.log n) ^ (A+2) := by
  have hB : 0 < A + 2 := by linarith
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (numScales hB), ht.eventually_ge_atTop 20,
    ((tendsto_rpow_atTop hB).comp ht).eventually_ge_atTop 10, eventually_ge_atTop 4]
    with n hr hn hL hn4
  change 20 ≤ log n at hn
  let L := (log n) ^ (A+2)
  change 10 ≤ L at hL
  have hL' : 0 < L := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨r, hR, hr⟩ := hr
  change L ≤ (9:ℝ)^r at hR
  obtain ⟨q, hqpow, hq, hQ⟩ := dyadic (x := √(n:ℝ)) (by
    rw [Real.le_sqrt (by norm_num) hn'.le]
    norm_num
    exact_mod_cast hn4)
  have hq' : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  let x := log n - log 2 - log q - log 2 - 2/L
  have hx : 1100 * (r : ℝ)^2 ≤ x := by
    have h := log_le_log hq' hQ
    rw [log_sqrt hn'.le] at h
    have h2 : 2 / L ≤ 1 := by rw [div_le_iff₀ hL']; linarith
    unfold x
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨a, ha, ha', hl, hu⟩ := logApprox r x hx
  let b : ℕ := 2 * a
  have hb : 0 < (b : ℝ) := by unfold b; push_cast; positivity
  have hs : log (2 * (q : ℝ) * (b : ℝ)) = log 2 + log q + (log 2 + log a) := by
    unfold b
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hq'.ne',
      log_mul (by norm_num) ha'.ne']
  have hu' : x - log a ≤ 3/L := hu.trans (div_le_div_of_nonneg_left (by norm_num) hL' hR)
  obtain ⟨lo, hi, l, u⟩ := sizeOfLog hn' (y := 2 * (q : ℝ) * (b : ℝ)) (by positivity) hL
    (by unfold x at hl; linarith) (by unfold x at hu'; linarith [show 5/L = 2/L + 3/L by ring])
  obtain ⟨h1, h2⟩ := factorSizes hn' hb hq hQ lo hi
  exact ⟨q, b, hqpow, Had.mul Had.two ha, even_two_mul _, hq, hQ, h1, h2, l, u⟩

end BinaryRange

/-!
# Cost and capacity of the binary construction

The logarithmic loss splits into an error in the number of digits and
an error in the radix. At the sizes chosen by `eventual_sizes`, both fit
the requested power-logarithmic budget.
-/

namespace BinaryRange

open Real Filter

private lemma logLoss (A n m R : ℝ) (hn : 4 ≤ n) (hlog : 1 ≤ log n)
    (hR : 0 < R) (hm : 0 < m) (hmR : m ≤ 4 * R)
    (hG : n - 2*m ≤ 10 * n / (log n)^(A+2))
    (he : n/4 - R ≤ 4 * (n / (log n)^(A+2))) :
    n/2 * log (n/4) - 30 * n / (log n)^A < m * log R := by
  have hn' : 0 < n := by linarith
  have hlog' : 0 < log n := by linarith
  let u := n / (log n)^(A+2)
  have hu : 0 < u := by unfold u; positivity
  have hlog4 : log (n/4) ≤ log n := log_le_log (by positivity) (by linarith)
  have h1 : (n/2 - m) * log (n/4) ≤ (5*u) * log n := by
    rw [mul_div_assoc] at hG
    change n - 2*m ≤ 10*u at hG
    exact mul_le_mul (by linarith) hlog4 (log_nonneg (by linarith)) (by positivity)
  have h2 : m * (log (n/4) - log R) ≤ 16 * u := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < n/4/R)
    rw [log_div (by positivity) hR.ne', le_sub_iff_add_le, le_div_iff₀ hR] at h
    change n/4 - R ≤ 4*u at he
    have h' : log (n/4) - log R ≤ 4*u/R := by
      rw [le_div_iff₀ hR]
      linarith
    calc
      _ ≤ m * (4*u/R) := mul_le_mul_of_nonneg_left h' hm.le
      _ ≤ (4*R) * (4*u/R) := mul_le_mul_of_nonneg_right hmR (by positivity)
      _ = 16 * u := by field_simp; ring
  have heq : 30 * n / (log n)^A = 30 * u * log n * log n := by
    unfold u
    rw [rpow_add hlog', rpow_two]
    field_simp
  rw [heq]
  have h3 := le_mul_of_one_le_right hu.le hlog
  have h4 := le_mul_of_one_le_right (mul_pos hu hlog').le hlog
  linarith

private lemma chooseRadix (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) (he : Even b) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ q*b ∧ 2*R + b = q*b + 2 ∧ q*b ≤ 4*R := by
  obtain ⟨a, rfl⟩ := he
  have ha := Nat.mul_le_mul_right a hq
  rw [Nat.mul_add]
  refine ⟨q*a+1-a, ?_⟩
  omega

private lemma chooseCost (n q : ℝ) (hn : 4 ≤ n) (hlog : 1 ≤ log n) (hq : q ≤ √n) :
    ∃ d : ℕ, 4*n + 4 < (2:ℝ)^d ∧
      (4*(d:ℝ)+1)*(2*q) + 4*(d:ℝ) + 4 ≤ 200 * √n * log n := by
  let d := ⌈8 * log n⌉₊
  have hn' : 0 < n := by linarith
  have hlog' : 0 < log n := by linarith
  have hs : 1 ≤ √n := by rw [le_sqrt (by norm_num) hn'.le]; linarith
  refine ⟨d, ?_, ?_⟩
  · have h : n^4 ≤ (2:ℝ)^d := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      push_cast
      have hd : 8 * log n ≤ (d : ℝ) := Nat.le_ceil _
      have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)]
    refine lt_of_lt_of_le ?_ h
    nlinarith [show 4 * n ≤ n^2 by nlinarith, sq_nonneg (n^2-1)]
  · have hd : (d : ℝ) ≤ 9 * log n := by
      unfold d
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * log n)]
    have h1 : 4*(d:ℝ)+1 ≤ 37 * log n := by linarith
    have h2 := mul_le_mul (show 2*q ≤ 2*√n by linarith) h1 (by positivity) (by positivity)
    have h3 := le_mul_of_one_le_left hlog'.le hs
    linarith

private lemma costFits (A : ℝ) :
    ∀ᶠ n : ℝ in atTop, 200 * √n * log n ≤ n / (log n)^(A+2) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (A+2+1)
      (show (0:ℝ) < 1/2 by norm_num)).def (show (0:ℝ) < 1/200 by norm_num)
  filter_upwards [ht, eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0]
    with n h hn hl
  rw [← sqrt_eq_rpow, rpow_add_one hl.ne', Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_left h (sqrt_nonneg n)
  linarith [sq_sqrt hn.le]

/-- The radix and dimension estimates use a common choice of the parameters
for the entire interval, including both signs. -/
theorem eventual_bounds (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ q b R d : ℕ,
      (∃ r : ℕ, q = 2^(r+1)) ∧ Had b ∧ 1 ≤ R ∧ R ≤ q*b ∧ 2*R + b = q*b + 2 ∧
      4*(q*b)+4 < 2^d ∧ 2*(q*b) + (4*d+1)*(2*q) + 4*d + 4 ≤ n ∧
      Real.exp (((n : ℝ) / 2) * Real.log ((n : ℝ) / 4) -
        C * (n : ℝ) / (Real.log n) ^ A) < (R : ℝ)^(q*b) := by
  refine ⟨30, by norm_num, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventual_sizes A hA, ht.eventually (costFits A), ht.eventually_ge_atTop 16,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hs hc hn hl
  obtain ⟨q, b, hqpow, hHad, heven, hq, hQ, hb, hB, hg, hG⟩ := hs
  change 16 ≤ (n:ℝ) at hn
  change 1 ≤ log n at hl
  have hn' : 0 < (n:ℝ) := by linarith
  have h4 : 4 ≤ (n:ℝ) := by linarith
  have hs4 : 4 ≤ √(n:ℝ) := by rw [le_sqrt (by norm_num) hn'.le]; linarith
  have hq2 : 2 ≤ q := by exact_mod_cast (by linarith : 2 ≤ (q:ℝ))
  have hb1 : 1 ≤ b := by exact_mod_cast (by linarith : 1 ≤ (b:ℝ))
  obtain ⟨R, hR, hRm, he, hmR⟩ := chooseRadix q b hq2 hb1 heven
  obtain ⟨d, hd, hd'⟩ := chooseCost _ _ h4 hl hQ
  refine ⟨q, b, R, d, hqpow, hHad, hR, hRm, he, ?_, ?_, ?_⟩
  · have hmn : (q:ℝ) * (b:ℝ) ≤ (n:ℝ) :=
      (mul_le_mul hQ hB (by positivity) (by positivity)).trans (mul_self_sqrt hn'.le).le
    exact_mod_cast (by linarith : 4*((q:ℝ) * (b:ℝ))+4 < (2:ℝ)^d)
  · exact_mod_cast (show 2*((q:ℝ)*(b:ℝ)) + (4*(d:ℝ)+1)*(2*(q:ℝ)) + 4*(d:ℝ) + 4 ≤
      (n:ℝ) by linarith)
  · have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
    have hm : 0 < ((q*b:ℕ):ℝ) := by exact_mod_cast (show 0 < q*b by omega)
    have hm' : ((q*b:ℕ):ℝ) ≤ 4 * (R:ℝ) := by exact_mod_cast hmR
    rw [← log_lt_log_iff (by positivity) (by positivity), log_exp, log_pow]
    refine logLoss A _ _ _ h4 hl hR' hm hm' ?_ ?_
    · rw [Nat.cast_mul, ← mul_assoc]
      exact hG
    · have he' : 2*(R:ℝ)+(b:ℝ) = (q:ℝ)*(b:ℝ)+2 := by exact_mod_cast he
      have hb' : (b:ℝ) ≤ (n:ℝ)/(log n)^(A+2) := by
        refine hB.trans (le_trans ?_ hc)
        have h := le_mul_of_one_le_right (sqrt_nonneg (n:ℝ)) hl
        linarith [sqrt_nonneg (n:ℝ)]
      rw [mul_div_assoc] at hG
      linarith

end BinaryRange

/-! A doubled conference matrix and the tensor providing whole blocks of holes.
We only need its square and its entrywise support. -/

namespace BinaryRange

open Matrix
open scoped Kronecker

private lemma move_square {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {X : Matrix I I ℤ} {a : ℤ} (e : J ≃ I) (hx : X * X = a • 1) :
    X.submatrix e e * X.submatrix e e = a • 1 := by
  rw [submatrix_mul_equiv, hx]
  change a • (1 : Matrix I I ℤ).submatrix e e = _
  rw [submatrix_one_equiv]

private lemma conference (r : ℕ) :
    ∃ Q : Matrix (Fin (2^r)) (Fin (2^r)) ℤ,
      (∀ i j, if i = j then Q i j = 0 else Q i j = 1 ∨ Q i j = -1) ∧
      Q * Q = (1 - (2:ℤ)^r) • (1 : Matrix (Fin (2^r)) (Fin (2^r)) ℤ) := by
  induction r with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    intro i j
    have : i = j := by apply Fin.ext; have h := i.isLt; have h2 := j.isLt; simp at h h2; omega
    simp [this]
  | succ r ih =>
    obtain ⟨Q, hQ, hsq⟩ := ih
    let X := fromBlocks Q (Q + 1) (Q - 1) (-Q)
    let e : Fin (2^(r+1)) ≃ Fin (2^r) ⊕ Fin (2^r) :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    refine ⟨X.submatrix e e, ?_, move_square e ?_⟩
    · intro i j
      simp only [submatrix_apply, ← e.injective.eq_iff (a := i) (b := j)]
      generalize e i = u
      generalize e j = v
      rcases u with i|i <;> rcases v with j|j <;>
        have h := hQ i j <;> by_cases hij : i = j <;>
        simp [X, one_apply, hij] at h ⊢ <;> omega
    · have hh : (1 - (2:ℤ)^(r+1)) • (1 : Matrix (Fin (2^r)) (Fin (2^r)) ℤ) =
          (1 - (2:ℤ)^r) • (1 : Matrix (Fin (2^r)) (Fin (2^r)) ℤ) +
          (1 - (2:ℤ)^r) • (1 : Matrix (Fin (2^r)) (Fin (2^r)) ℤ) - 1 := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, pow_succ]
        ring
      unfold X
      rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, smul_zero, hh]
      congr 1 <;> simp only [add_mul, sub_mul, mul_add, mul_sub, mul_one, one_mul, neg_mul,
        mul_neg, neg_neg, hsq] <;> abel

/-- The tensor has off-block signs and square of weight (q−1)b with negative sign. -/
theorem tensor_holes {q b : ℕ} (hq : ∃ r : ℕ, q = 2^(r+1))
    {H : Matrix (Fin b) (Fin b) ℤ} (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hh : H * H = (b : ℤ) • 1) :
    ∃ G : Matrix (Fin (q*b)) (Fin (q*b)) ℤ,
      (∀ i j, if i.divNat = j.divNat then G i j = 0 else G i j = 1 ∨ G i j = -1) ∧
      G * G = (((1 - (q:ℤ)) * b) : ℤ) • (1 : Matrix (Fin (q*b)) (Fin (q*b)) ℤ) := by
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨Q, hQ, hsq⟩ := conference (r+1)
  let e : Fin (2^(r+1)*b) ≃ Fin (2^(r+1)) × Fin b := finProdFinEquiv.symm
  refine ⟨(Q ⊗ₖ H).submatrix e e, ?_, move_square e ?_⟩
  · intro i j
    change if (e i).1 = (e j).1 then Q (e i).1 (e j).1 * H (e i).2 (e j).2 = 0
      else Q (e i).1 (e j).1 * H (e i).2 (e j).2 = 1 ∨ Q (e i).1 (e j).1 * H (e i).2 (e j).2 = -1
    have h := hQ (e i).1 (e j).1
    split at h
    · rw [h, zero_mul]; simp [*]
    · rcases h with h|h <;> rcases hs (e i).2 (e j).2 with t|t <;> simp [*]
  · rw [← mul_kronecker_mul, hsq, hh, smul_kronecker, kronecker_smul, one_kronecker_one,
      smul_smul, Nat.cast_pow, Nat.cast_ofNat]

end BinaryRange

/-! A cyclic row permutation of a unit lower bidiagonal system
places the recurrence on the main and upper diagonals. -/

namespace BinaryRange

open Matrix

/-- The powers of the negative radix solve a unimodular shifted system
with a binary right-hand side. -/
theorem shifted_system (m R : ℕ) (hr : 1 ≤ R) :
    ∃ D : Matrix (Fin m) (Fin m) ℤ, IsUnit D.det ∧ (∀ i j, |D i j| ≤ (R : ℤ)) ∧
      (∀ i j, i.val + 1 < m → D i j =
        (if i = j then (R : ℤ) else 0) + (if i.val + 1 = j.val then 1 else 0)) ∧
      ∀ i, (D *ᵥ (fun j => (-(R : ℤ)) ^ j.val)) i = 0 ∨
        (D *ᵥ (fun j => (-(R : ℤ)) ^ j.val)) i = 1 := by
  let S : Matrix (Fin m) (Fin m) ℤ := of fun i j => if i.val = j.val + 1 then R else 0
  have hS (i j : Fin m) : S i j = if i.val = j.val + 1 then (R : ℤ) else 0 := rfl
  have htri : (1 + S).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [one_apply, hS, hij.ne, show i.val ≠ j.val + 1 by omega]
  have hdet : (1 + S).det = 1 := by
    rw [det_of_isLowerTriangular _ htri]
    simp [hS]
  have hbound (i j : Fin m) : |(1 + S) i j| ≤ (R : ℤ) := by
    by_cases h : i = j
    · simp [h, hS, hr]
    · simp only [Matrix.add_apply, one_apply, ite_eq_right h, zero_add, hS]
      split <;> simp
  let y : Fin m → ℤ := fun j => (-(R : ℤ)) ^ j.val
  have hsol (i : Fin m) : ((1 + S) *ᵥ y) i = 0 ∨ ((1 + S) *ᵥ y) i = 1 := by
    rw [add_mulVec, one_mulVec, Pi.add_apply]
    by_cases hi : i.val = 0
    · right
      simp [mulVec, dotProduct, hS, hi, y]
    · left
      let j : Fin m := ⟨i.val - 1, by omega⟩
      have hij : i.val = j.val + 1 := by dsimp [j]; omega
      have hx : (S *ᵥ y) i = (R : ℤ) * y j := by
        change (∑ x, S i x * y x) = _
        rw [Fintype.sum_eq_single j, hS, ite_eq_left hij]
        intro x hx
        rw [hS, ite_eq_right (show i.val ≠ x.val + 1 by omega), zero_mul]
      rw [hx]
      dsimp only [y]
      rw [hij, pow_succ]
      ring
  refine ⟨(1 + S).submatrix (finRotate m) (Equiv.refl _), ?_, fun i j => hbound _ _, ?_, ?_⟩
  · rw [Int.isUnit_iff_abs_eq, abs_det_submatrix_equiv_equiv, hdet, abs_one]
  · intro i j hi
    have rot : (finRotate m i).val = i.val + 1 := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ n => exact coe_finRotate_of_ne_last (by intro h; subst i; simp at hi)
    simp only [submatrix_apply, Equiv.refl_apply, Matrix.add_apply, one_apply, hS,
      Fin.ext_iff, rot, Nat.add_right_cancel_iff]
    rw [add_comm]
  · intro i
    rw [submatrix_mulVec_equiv]
    exact hsol (finRotate m i)

end BinaryRange

/-! The holes are entire blocks of size b. Put the extra diagonal 1 in
the equation x = (G+1)y and also in T. This leaves radix 1 + (q−1)b/2.
All interior rows of a block then require the same correction. -/

namespace BinaryRange

open Matrix

variable {q b : ℕ}

private lemma next_in_block (i : Fin (q*b)) (hi : i.modNat.val + 1 < b) :
    i.val + 1 < q*b ∧ ∀ j : Fin (q*b), i.val + 1 = j.val → i.divNat = j.divNat := by
  let t : Fin q × Fin b := (i.divNat, ⟨i.modNat.val + 1, hi⟩)
  have he : (finProdFinEquiv t).val = i.val + 1 := by
    change i.val % b + 1 + b * (i.val / b) = i.val + 1
    have h := Nat.mod_add_div i.val b
    omega
  refine ⟨he ▸ (finProdFinEquiv t).isLt, ?_⟩
  intro j hj
  have e : finProdFinEquiv t = j := Fin.ext (he.trans hj)
  subst j
  exact (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply t)).symm

private lemma product_bound {m : ℕ} {B X : Matrix (Fin m) (Fin m) ℤ}
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1) (hx : ∀ i j, |X i j| ≤ 1) (i j : Fin m) :
    |(B * X) i j| ≤ (m : ℤ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro k _
      rcases hb i k with h|h <;> simp [h, hx]
    _ = _ := by simp

private lemma correction_identity {m R : ℕ} (F G B T D : Matrix (Fin m) (Fin m) ℤ)
    (hsq : G * G = (2 - 2*(R:ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hb : (2:ℤ) • B = F - G)
    {i j : Fin m} {s : ℤ}
    (ht : 2 * T i j = F i j + G i j + 2 * (1 : Matrix (Fin m) (Fin m) ℤ) i j + 2*s)
    (hd : D i j = R * (1 : Matrix (Fin m) (Fin m) ℤ) i j + s) :
    2 * (D - B * (G+1) - T) i j = -(F*G) i j - 2 * F i j := by
  have h : (2:ℤ) • (B * (G+1)) = F*G + F - (G*G + G) := by
    rw [← smul_mul_assoc, hb, sub_mul, mul_add, mul_add, mul_one, mul_one]
  rw [hsq] at h
  have he := congrArg (fun A : Matrix (Fin m) (Fin m) ℤ => A i j) h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply] at he ⊢
  linear_combination 2 * hd - he - ht

/-- The two right blocks require one correction row per block interior
and one per block end. All coefficients have a logarithmic bit budget. -/
theorem binary_blocks {R d : ℕ} (he : 2*R + b = q*b + 2)
    (hcost : 4*(q*b)+4 < 2^d)
    (G D : Matrix (Fin (q*b)) (Fin (q*b)) ℤ)
    (hg : ∀ i j, if i.divNat = j.divNat then G i j = 0 else G i j = 1 ∨ G i j = -1)
    (hsq : G * G = ((1 - (q:ℤ)) * b) • (1 : Matrix (Fin (q*b)) (Fin (q*b)) ℤ))
    (hd : ∀ i j, |D i j| ≤ (R:ℤ))
    (hdi : ∀ i j, i.val + 1 < q*b → D i j =
      (if i = j then (R : ℤ) else 0) + (if i.val + 1 = j.val then 1 else 0)) :
    ∃ (p : Fin (q*b) → Bool × Fin q) (B T : Matrix (Fin (q*b)) (Fin (q*b)) ℤ),
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      (∀ i j, (B+1) i j = 0 ∨ (B+1) i j = 1) ∧
      (∀ i j, T i j = 0 ∨ T i j = 1) ∧
      (∀ i j, (T-(G+1)) i j = 0 ∨ (T-(G+1)) i j = 1) ∧
      (∀ i j, |(D - B * (G+1) - T) i j| < 2^d) ∧
      ∀ i i', p i = p i' → ∀ j,
        (D - B * (G+1) - T) i j = (D - B * (G+1) - T) i' j := by
  let p : Fin (q*b) → Bool × Fin q := fun i =>
    (decide (i.modNat.val + 1 < b), i.divNat)
  let F : Matrix (Fin (q*b)) (Fin (q*b)) ℤ :=
    of fun i j => if i.divNat = j.divNat then 0 else 1
  let B : Matrix (Fin (q*b)) (Fin (q*b)) ℤ := of fun i j => if G i j = -1 then 1 else 0
  let T : Matrix (Fin (q*b)) (Fin (q*b)) ℤ := of fun i j =>
    if i.divNat = j.divNat then (if i = j ∨ i.val+1 = j.val then 1 else 0)
    else (if G i j = 1 then 1 else 0)
  have hdiag (i : Fin (q*b)) : G i i = 0 := by simpa using hg i i
  have hb (i j) : B i j = 0 ∨ B i j = 1 := by
    simp only [B, of_apply]; split <;> simp
  have ht (i j) : T i j = 0 ∨ T i j = 1 := by
    simp only [T, of_apply]; split_ifs <;> simp
  have hx (i j) : |(G + 1) i j| ≤ 1 := by
    by_cases h : i = j
    · simp [h, hdiag]
    · simp only [Matrix.add_apply, one_apply, ite_eq_right h, add_zero]
      have hv := hg i j
      rw [abs_le]; split at hv <;> omega
  refine ⟨p, B, T, hb, ?_, ht, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · simp [h, B, hdiag]
    · simpa [one_apply, h] using hb i j
  · intro i j
    by_cases h : i = j
    · simp [h, hdiag, T]
    · have hv := hg i j
      split at hv
      · next heq =>
          simp only [Matrix.sub_apply, Matrix.add_apply, one_apply, ite_eq_right h, hv,
            add_zero, sub_zero]
          exact ht i j
      · next hne => rcases hv with hv|hv <;> simp [T, hne, hv, one_apply, h]
  · intro i j
    have h1 := product_bound hb hx i j
    have h2 := hd i j
    have h3 := ht i j
    have h4 : ((4*(q*b)+4 : ℕ) : ℤ) < 2^d := by exact_mod_cast hcost
    simp only [Matrix.sub_apply]
    rw [abs_le] at h1 h2
    rw [abs_lt]
    omega
  · have hw : (1 - (q:ℤ)) * b = 2 - 2*(R:ℤ) := by
      have h : 2*(R:ℤ) + b = (q:ℤ)*b + 2 := by exact_mod_cast he
      rw [sub_mul, one_mul]; omega
    rw [hw] at hsq
    have hB : (2:ℤ) • B = F - G := by
      ext i j
      have h := hg i j
      split at h
      · next hij => simp [B, F, hij, h]
      · next hij => rcases h with h|h <;> simp [B, F, hij, h]
    have interior (i j : Fin (q*b)) (hi : i.modNat.val + 1 < b) :
        2 * (D - B * (G+1) - T) i j = -(F*G) i j - 2 * F i j := by
      obtain ⟨hil, hij⟩ := next_in_block i hi
      apply correction_identity F G B T D hsq hB (s := if i.val+1 = j.val then 1 else 0)
      · have h := hg i j
        split at h
        · next heq =>
            by_cases h' : i = j
            · subst j; simp [T, F, hdiag]
            · simp only [F, T, of_apply, heq, h, one_apply, h', ite_true, ite_false, false_or]
              split <;> omega
        · next hne =>
            have hn : i ≠ j := fun h => hne (congrArg Fin.divNat h)
            have hs : i.val+1 ≠ j.val := mt (hij j) hne
            rcases h with h|h <;> simp [T, F, hne, h, one_apply, hn, hs]
      · rw [hdi i j hil, one_apply]
        split <;> simp
    intro i i' eq j
    have heq : i.divNat = i'.divNat := congrArg Prod.snd eq
    have hiff : (i.modNat.val + 1 < b) ↔ (i'.modNat.val + 1 < b) := by
      have hf := congrArg Prod.fst eq
      change decide (i.modNat.val + 1 < b) = decide (i'.modNat.val + 1 < b) at hf
      constructor
      · intro h; exact of_decide_eq_true (hf.symm.trans (decide_eq_true h))
      · intro h; exact of_decide_eq_true (hf.trans (decide_eq_true h))
    by_cases hi : i.modNat.val + 1 < b
    · have hF (k) : F i k = F i' k := by simp [F, heq]
      have hFG : (F*G) i j = (F*G) i' j := by simp only [mul_apply, hF]
      have h := interior i j hi
      rw [hFG, hF] at h
      exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (h.trans (interior i' j (hiff.mp hi)).symm)
    · have him : i.modNat = i'.modNat := by omega
      have ee : i = i' := finProdFinEquiv.symm.injective (Prod.ext heq him)
      rw [ee]

end BinaryRange

/-!
Binary elimination for signed matrix updates. Each binary place uses two negative
copies, with the positive digit folded into the first copy, and one output block.
All auxiliary variables are determined by a unit triangular system.
-/

namespace BinaryRange

open Matrix

variable {I J K L : Type}

private def Bits (A : Matrix I J ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

private theorem bits_zero : Bits (0 : Matrix I J ℤ) :=
  fun _ _ => Or.inl rfl

private theorem bits_one [DecidableEq I] : Bits (1 : Matrix I I ℤ) := by
  intro i j
  by_cases h : i = j <;> simp [one_apply, h]

private theorem bits_rows {A : Matrix I K ℤ} {B : Matrix J K ℤ}
    (hA : Bits A) (hB : Bits B) : Bits (fromRows A B) := by
  rintro (i | i) j
  · exact hA i j
  · exact hB i j

private theorem bits_cols {A : Matrix I J ℤ} {B : Matrix I K ℤ}
    (hA : Bits A) (hB : Bits B) : Bits (fromCols A B) := by
  rintro i (j | j)
  · exact hA i j
  · exact hB i j

private theorem bits_blocks {A : Matrix I J ℤ} {B : Matrix I K ℤ}
    {C : Matrix L J ℤ} {D : Matrix L K ℤ} (hA : Bits A) (hB : Bits B)
    (hC : Bits C) (hD : Bits D) : Bits (fromBlocks A B C D) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact bits_rows (bits_cols hA hB) (bits_cols hC hD)

private theorem split_digit (x b : ℤ) (hx : |x| < b * 2) :
    ∃ y p n : ℤ, |y| < b ∧ (p = 0 ∨ p = 1) ∧ (n = 0 ∨ n = 1) ∧ x = y + y + p - n := by
  rw [abs_lt] at hx
  by_cases h : 0 ≤ x
  · refine ⟨x / 2, x % 2, 0, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [abs_lt]; omega
    all_goals omega
  · refine ⟨-((-x) / 2), 0, (-x) % 2, ?_, Or.inl rfl, ?_, ?_⟩
    · rw [abs_lt]; omega
    all_goals omega

private theorem append_eq [Fintype K] [Fintype J] [DecidableEq J]
    {T : Matrix K K ℤ} {C F : Matrix K I ℤ} {E : Matrix J K ℤ} {N V : Matrix J I ℤ}
    (ht : C + T * F = 0) (hv : N + E * F + V = 0) :
    fromRows C N + fromBlocks T 0 E 1 * fromRows F V = 0 := by
  rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, add_zero]
  ext (i | i) j
  · exact congrArg (fun M : Matrix K I ℤ => M i j) ht
  · rw [add_assoc] at hv
    exact congrArg (fun M : Matrix J I ℤ => M i j) hv

/-- The last block of the auxiliary solution is exactly the requested map. -/
private theorem compute_rows [Fintype J] [DecidableEq J]
    {d : ℕ} {V : Matrix J I ℤ} (hV : ∀ j i, |V j i| < 2 ^ d) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (T : Matrix (K ⊕ J) (K ⊕ J) ℤ)
        (C : Matrix (K ⊕ J) I ℤ) (F : Matrix K I ℤ),
      Fintype.card K = 3 * d * Fintype.card J ∧ Bits T ∧ Bits C ∧
      T.det = 1 ∧ C + T * fromRows F V = 0 := by
  induction d generalizing V with
  | zero =>
    have h : V = 0 := by
      ext j i
      have hx := hV j i
      rw [pow_zero, abs_lt] at hx
      rw [Matrix.zero_apply]
      omega
    refine ⟨Empty, inferInstance, inferInstance, 1, 0, 0, ?_, bits_one, bits_zero, det_one, ?_⟩
    · simp
    · simp [h]
  | succ d ih =>
    have hs := fun j i => split_digit (V j i) (2 ^ d) (by rw [← pow_succ]; exact hV j i)
    choose y p n hy hp hn he using hs
    let W : Matrix J I ℤ := of y
    let P : Matrix J I ℤ := of p
    let N : Matrix J I ℤ := of n
    have hw : V = W + W + P - N := by
      ext j i
      exact he j i
    obtain ⟨K, _, _, T, C, F, hK, hT, hC, hdet, ht⟩ := ih (V := W) hy
    let E : Matrix J (K ⊕ J) ℤ := fromCols 0 1
    let E' : Matrix (J ⊕ J) (K ⊕ J) ℤ := fromRows E E
    let G : Matrix (J ⊕ J) I ℤ := fromRows (-(W + P)) (-W)
    let T' := fromBlocks T 0 E' (1 : Matrix (J ⊕ J) (J ⊕ J) ℤ)
    let C' := fromRows C (fromRows P (0 : Matrix J I ℤ))
    let F' := fromRows (fromRows F W) G
    let H : Matrix J ((K ⊕ J) ⊕ J ⊕ J) ℤ := fromCols 0 (fromCols 1 1)
    have hE : Bits E := bits_cols bits_zero bits_one
    have hT' : Bits T' := bits_blocks hT bits_zero (bits_rows hE hE) bits_one
    have hC' : Bits C' := bits_rows hC (bits_rows hp bits_zero)
    have hH : Bits H := bits_cols bits_zero (bits_cols bits_one bits_one)
    have hf : C' + T' * F' = 0 := by
      apply append_eq ht
      dsimp only [E', E, G]
      rw [fromRows_mul, fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
      ext (j | j) i <;> simp
      ring
    refine ⟨(K ⊕ J) ⊕ J ⊕ J, inferInstance, inferInstance, fromBlocks T' 0 H 1,
      fromRows C' N, F', ?_, bits_blocks hT' bits_zero hH bits_one,
      bits_rows hC' hn, ?_, append_eq hf ?_⟩
    · simp only [Fintype.card_sum, hK]
      ring
    · dsimp only [T']
      rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, hdet, det_one, det_one, one_mul, one_mul]
    · dsimp only [H, F', G]
      rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, fromCols_mul_fromRows,
        Matrix.one_mul, Matrix.one_mul, hw]
      abel

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem append_system {d : ℕ} {A : Matrix I I ℤ} {B : Matrix I J ℤ}
    {V : Matrix J I ℤ} {z a : I → ℤ} (hA : Bits A) (hB : Bits B)
    (hV : ∀ j i, |V j i| < 2 ^ d) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hz : (A + B * V) *ᵥ z = a) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (M : Matrix L L ℤ)
        (w c : L → ℤ) (e : I ↪ L) (f : J → L),
      Fintype.card L = Fintype.card I + (3 * d + 1) * Fintype.card J ∧
      Bits M ∧ M.det = (A + B * V).det ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
      M *ᵥ w = c ∧ (∀ i, w (e i) = z i) ∧ ∀ j, w (f j) = (V *ᵥ z) j := by
  obtain ⟨K, _, _, T, C, F, hK, hT, hC, hdet, ht⟩ := compute_rows hV
  let E : Matrix I (K ⊕ J) ℤ := fromCols 0 B
  let G := fromRows F V
  have he : E * G = B * V := by
    simp [E, G, fromCols_mul_fromRows]
  refine ⟨I ⊕ K ⊕ J, inferInstance, inferInstance, fromBlocks A E C T,
    Sum.elim z (G *ᵥ z), Sum.elim a 0, ⟨Sum.inl, Sum.inl_injective⟩, fun j => .inr (.inr j),
    ?_, bits_blocks hA (bits_cols bits_zero hB) hC hT, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · simp only [Fintype.card_sum, hK]
    ring
  · have hmul :
        fromBlocks A E C T * fromBlocks (1 : Matrix I I ℤ) 0 G (1 : Matrix (K ⊕ J) (K ⊕ J) ℤ)
          = fromBlocks (A + B * V) E 0 T := by
      rw [fromBlocks_multiply, Matrix.mul_one, he, Matrix.mul_zero, Matrix.mul_one, zero_add,
        Matrix.mul_one, Matrix.mul_zero, Matrix.mul_one, zero_add, show C + T * G = 0 from ht]
    have hd := congrArg Matrix.det hmul
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one,
      hdet, one_mul, mul_one, mul_one] at hd
    exact hd
  · rintro (i | i)
    · exact ha i
    · exact Or.inl rfl
  · rw [fromBlocks_mulVec]
    change Sum.elim (A *ᵥ z + E *ᵥ (G *ᵥ z)) (C *ᵥ z + T *ᵥ (G *ᵥ z)) = Sum.elim a 0
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← add_mulVec, he,
      show C + T * G = 0 from ht, hz, zero_mulVec]

/-- Implement a binary selection of signed linear forms by a binary system,
preserving the solution in the original coordinates and the determinant unit. -/
theorem binary_update {d : ℕ} {A : Matrix I I ℤ} {B : Matrix I J ℤ}
    {V : Matrix J I ℤ} {z a : I → ℤ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hV : ∀ j i, |V j i| < 2 ^ d)
    (hd : IsUnit (A + B * V).det) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hz : (A + B * V) *ᵥ z = a) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (M : Matrix K K ℤ)
        (w c : K → ℤ) (e : I ↪ K),
      Fintype.card K ≤ Fintype.card I + (4 * d + 1) * Fintype.card J ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ IsUnit M.det ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
      M *ᵥ w = c ∧ ∀ i, w (e i) = z i := by
  obtain ⟨K, _, _, M, w, c, e, _, hK, hM, hdet, hc, hw, he, _⟩ :=
    append_system hA hB hV ha hz
  refine ⟨K, inferInstance, inferInstance, M, w, c, e, ?_, hM, hdet.symm ▸ hd, hc, hw, he⟩
  rw [hK]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- Compute an additional signed linear form in the solution coordinates. -/
theorem binary_output {d : ℕ} {M : Matrix I I ℤ} {z a v : I → ℤ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hu : IsUnit M.det)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hz : M *ᵥ z = a) (hv : ∀ i, |v i| < 2 ^ d) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (N : Matrix K K ℤ)
        (w c : K → ℤ) (i : K),
      Fintype.card K ≤ Fintype.card I + 4 * d + 2 ∧
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ IsUnit N.det ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
      N *ᵥ w = c ∧ w i = v ⬝ᵥ z := by
  let V : Matrix Unit I ℤ := of (fun _ => v)
  have hV : ∀ j i, |V j i| < 2 ^ d := fun _ => hv
  obtain ⟨K, _, _, N, w, c, _, f, hK, hN, hdet, hc, hw, _, hf⟩ :=
    append_system (A := M) (B := 0) (z := z) hM bits_zero hV ha (by simpa using hz)
  simp only [Matrix.zero_mul, add_zero] at hdet
  refine ⟨K, inferInstance, inferInstance, N, w, c, f (), ?_, hN, hdet.symm ▸ hu, hc, hw, hf ()⟩
  rw [hK, Fintype.card_unit, mul_one]
  omega

end BinaryRange

/-! Simultaneous row corrections and elimination in the doubled binary system. -/

namespace BinaryRange

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
/-- Share one correction variable among all rows with a given label. -/
private theorem factor_rows (p : I → J) (K : Matrix I I ℤ) {d : ℕ}
    (hk : ∀ i j, |K i j| < 2^d) (hp : ∀ i i', p i = p i' → ∀ j, K i j = K i' j) :
    ∃ (U : Matrix I J ℤ) (V : Matrix J I ℤ), (∀ i j, U i j = 0 ∨ U i j = 1) ∧
      (∀ i j, |V i j| < 2^d) ∧ U * V = K := by
  classical
  let U : Matrix I J ℤ := of fun i t => if p i = t then 1 else 0
  let V : Matrix J I ℤ := of fun t j =>
    if h : ∃ i, p i = t then K h.choose j else 0
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i t
    by_cases h : p i = t <;> simp [U, h]
  · intro t j
    simp only [V, of_apply]
    split
    · apply hk
    · rw [abs_zero]
      exact pow_pos (by decide) _
  · ext i j
    simp only [mul_apply, U, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h : ∃ i', p i' = p i := ⟨i, rfl⟩
    simp only [V, of_apply, dite_eq_left h]
    exact hp _ i h.choose_spec j

/-- Subtracting the second block equation from the first gives x = Xy.
The second then gives Dy = a. -/
theorem eliminate_blocks (p : I → J) (B T X D : Matrix I I ℤ) (y : I → ℤ) {d : ℕ}
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hb' : ∀ i j, (B+1) i j = 0 ∨ (B+1) i j = 1)
    (ht : ∀ i j, T i j = 0 ∨ T i j = 1)
    (ht' : ∀ i j, (T-X) i j = 0 ∨ (T-X) i j = 1)
    (hd : IsUnit D.det)
    (ha : ∀ i, (D *ᵥ y) i = 0 ∨ (D *ᵥ y) i = 1)
    (hk : ∀ i j, |(D - B * X - T) i j| < 2^d)
    (hp : ∀ i i', p i = p i' → ∀ j, (D - B * X - T) i j = (D - B * X - T) i' j) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (M : Matrix L L ℤ)
        (w c : L → ℤ) (e : I ↪ L),
      Fintype.card L ≤ 2 * Fintype.card I + (4*d+1) * Fintype.card J ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ IsUnit M.det ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
      M *ᵥ w = c ∧ ∀ i, w (e i) = y i := by
  let A := fromBlocks (B+1) (T-X) B T
  let F := fromBlocks (B+1) (D - B * X - X) B (D - B * X)
  let K := D - B * X - T
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    rintro (i|i) (j|j)
    · exact hb' i j
    · exact ht' i j
    · exact hb i j
    · exact ht i j
  have hF : IsUnit F.det := by
    let E : Matrix I I ℤ := 1
    have eq : F = fromBlocks E E 0 E * (fromBlocks E 0 B E * fromBlocks E (-X) 0 D) := by
      simp only [E, fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one,
        zero_add, add_zero, mul_neg, F]
      congr 1 <;> abel
    rw [eq]
    simpa [det_mul, E] using hd
  obtain ⟨U, V, hU, hV, hUV⟩ := factor_rows (Sum.elim p p) (fromBlocks 0 K 0 K)
    (d := d) (by
      rintro (i|i) (j|j)
      · exact (abs_zero (α := ℤ)).trans_lt (pow_pos (by decide) _)
      · exact hk i j
      · exact (abs_zero (α := ℤ)).trans_lt (pow_pos (by decide) _)
      · exact hk i j) (by
      rintro (i|i) (i'|i') h (j|j) <;> first | rfl | exact hp i i' h j)
  have heq : A + U * V = F := by
    rw [hUV]
    simp only [A, K, F, fromBlocks_add, add_zero]
    congr 1 <;> abel
  let z := Sum.elim (X *ᵥ y) y
  let a := Sum.elim (D *ᵥ y) (D *ᵥ y)
  have hz : F *ᵥ z = a := by
    have hl : z ∘ Sum.inl = X *ᵥ y := rfl
    have hr : z ∘ Sum.inr = y := rfl
    simp only [F, fromBlocks_mulVec, hl, hr, add_mul, one_mul, sub_mulVec, add_mulVec,
      mulVec_mulVec, a]
    congr 1 <;> abel
  have haa : ∀ i, a i = 0 ∨ a i = 1 := by rintro (i|i) <;> exact ha i
  obtain ⟨L, _, _, M, w, c, e, hn, hm, hu, hc, hw, he⟩ :=
    binary_update hA hU hV (by rw [heq]; exact hF) haa (z := z) (by rw [heq]; exact hz)
  exact ⟨L, inferInstance, inferInstance, M, w, c,
    ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩,
    by simpa [Fintype.card_sum, two_mul] using hn, hm, hu, hc, hw, fun i => he (.inr i)⟩

end BinaryRange

/-! Recover a signed integer by reading one digit at each power of the radix. -/

namespace BinaryRange
open Matrix
private theorem signed_digits {m R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {z : I → ℤ} (e : Fin m ↪ I) (hR : 0 < R)
    (hp : ∀ j, |z (e j)| = (R : ℤ) ^ (j : ℕ)) {k : ℤ} (hk : |k| < (R : ℤ) ^ m) :
    ∃ v : I → ℤ, (∀ i, |v i| < (R : ℤ)) ∧ v ⬝ᵥ z = k := by
  have hk' : k.natAbs < R ^ m := by
    have : (k.natAbs : ℤ) < (R : ℤ) ^ m := by simpa using hk
    exact_mod_cast this
  obtain ⟨a, ha⟩ := finFunctionFinEquiv.surjective (⟨k.natAbs, hk'⟩ : Fin (R ^ m))
  have hsum : (∑ j : Fin m, ((a j : ℕ) : ℤ) * (R : ℤ) ^ (j : ℕ)) = |k| := by
    have hn := congrArg Fin.val ha
    rw [finFunctionFinEquiv_apply] at hn
    have : (∑ j : Fin m, ((a j : ℕ) : ℤ) * (R : ℤ) ^ (j : ℕ)) = (k.natAbs : ℤ) := by
      exact_mod_cast hn
    simpa using this
  let d : Fin m → ℤ := fun j => if 0 ≤ z (e j) then (a j : ℕ) else -((a j : ℕ) : ℤ)
  have hd : ∀ j, |d j| < (R : ℤ) := by
    intro j
    dsimp [d]
    split <;> simp
  have hprod (j : Fin m) : d j * z (e j) = ((a j : ℕ) : ℤ) * (R : ℤ) ^ (j : ℕ) := by
    rw [← hp j]
    dsimp [d]
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by omega), neg_mul, mul_neg]
  let v : I → ℤ := ∑ j, Pi.single (e j) (d j)
  have hv : ∀ i, |v i| < (R : ℤ) := by
    intro i
    simp only [v, Finset.sum_apply]
    by_cases h : ∃ j, i = e j
    · obtain ⟨j, rfl⟩ := h
      rw [Fintype.sum_eq_single j, Pi.single_eq_same]
      · exact hd j
      · intro x hx
        exact Pi.single_eq_of_ne (fun h => hx (e.injective h.symm)) _
    · push Not at h
      rw [Finset.sum_eq_zero (fun j _ => Pi.single_eq_of_ne (h j) _), abs_zero]
      exact_mod_cast hR
  have hvz : v ⬝ᵥ z = |k| := by simp [v, sum_dotProduct, single_dotProduct, hprod, hsum]
  by_cases h : 0 ≤ k
  · exact ⟨v, hv, by rwa [abs_of_nonneg h] at hvz⟩
  · exact ⟨-v, fun i => by simpa using hv i, by rw [neg_dotProduct, hvz, abs_of_neg (by omega), neg_neg]⟩

/-- Read any signed integer of magnitude less than the next radix power
in a binary extension with only logarithmic overhead in the radix. -/
theorem output_powers {I : Type} [Fintype I] [DecidableEq I] {d R m : ℕ}
    {M : Matrix I I ℤ} {z a : I → ℤ} {k : ℤ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hu : IsUnit M.det)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hz : M *ᵥ z = a)
    (e : Fin m ↪ I) (he : ∀ i, z (e i) = (-(R : ℤ)) ^ i.val)
    (hr : 0 < R) (hd : (R : ℤ) < 2 ^ d) (hk : |k| < (R : ℤ) ^ m) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (N : Matrix K K ℤ)
        (w c : K → ℤ) (i : K),
      Fintype.card K ≤ Fintype.card I + 4 * d + 2 ∧
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ IsUnit N.det ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
      N *ᵥ w = c ∧ w i = k := by
  obtain ⟨v, hv, hvz⟩ := signed_digits (z := z) e hr (by intro j; simp [he, abs_pow]) hk
  rw [← hvz]
  exact binary_output hM hu ha hz (fun i => (hv i).trans hd)

end BinaryRange

/-!
# Two exact endpoints from one binary linear system

Pad by an identity block, then add the right-hand side as a new column
and a unit row. This makes the negated solution part of a column of
the inverse. Repeating the operation restores its sign. Cramer's rule
produces the determinant witness with one column replacement.
-/

namespace BinaryRange

open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def Binary {n : ℕ} (B : Mat n) : Prop :=
  ∀ i j, B i j = 0 ∨ B i j = 1

section
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}
  {z a : I → ℤ} {k : ℤ} {n : ℕ}

omit [Fintype I] [DecidableEq I] in
private lemma block_binary {J : Type} [DecidableEq J] {B : Matrix I J ℤ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hB : ∀ i j, B i j = 0 ∨ B i j = 1) :
    ∀ i j : I ⊕ J, fromBlocks M B 0 1 i j = 0 ∨ fromBlocks M B 0 1 i j = 1 := by
  rintro (i|i) (j|j)
  · exact hM i j
  · exact hB i j
  · exact Or.inl rfl
  · simp only [fromBlocks_apply₂₂, one_apply]
    split <;> simp

omit [Fintype I] in
private lemma unit_vec_binary (i j : I) :
    (Pi.single i 1 : I → ℤ) j = 0 ∨ (Pi.single i 1 : I → ℤ) j = 1 := by
  rw [Pi.single_apply]
  split <;> simp

private lemma pad_system (d : ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hu : IsUnit M.det) (ha : ∀ i, a i = 0 ∨ a i = 1) (hz : M *ᵥ z = a) :
    ∃ (P : Matrix (I ⊕ Fin d) (I ⊕ Fin d) ℤ) (v b : I ⊕ Fin d → ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ IsUnit P.det ∧
      (∀ i, b i = 0 ∨ b i = 1) ∧ P *ᵥ v = b ∧ ∀ i, v (.inl i) = z i := by
  refine ⟨fromBlocks M 0 0 1, Sum.elim z 0, Sum.elim a 0,
    block_binary hM (fun _ _ => Or.inl rfl), ?_, ?_, ?_, fun _ => rfl⟩
  · simpa only [det_fromBlocks_zero₂₁, det_one, mul_one] using hu
  · rintro (i|i)
    · exact ha i
    · exact Or.inl rfl
  · simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hz,
      zero_mulVec, one_mulVec, add_zero]

private lemma border_system (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hu : IsUnit M.det) (ha : ∀ i, a i = 0 ∨ a i = 1) (hz : M *ᵥ z = a) :
    ∃ (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℤ) (v : I ⊕ Unit → ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ IsUnit P.det ∧
      P *ᵥ v = Pi.single (.inr ()) 1 ∧ ∀ i, v (.inl i) = -z i := by
  let B : Matrix I Unit ℤ := of fun i _ => a i
  have hb : B *ᵥ (fun _ => (1 : ℤ)) = a := by
    ext i
    simp [mulVec, dotProduct, B]
  refine ⟨fromBlocks M B 0 1, Sum.elim (-z) (fun _ => 1),
    block_binary hM (fun i _ => ha i), ?_, ?_, fun _ => rfl⟩
  · simpa only [det_fromBlocks_zero₂₁, det_one, mul_one] using hu
  · rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, hz, hb,
      neg_add_cancel, zero_mulVec, one_mulVec, zero_add]
    ext (i|i) <;> simp

private lemma det_of_inverse (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hu : IsUnit M.det) {i j : I} (hne : i ≠ j) (hk : M⁻¹ i j = k) :
    ∃ B : Matrix I I ℤ, (∀ r s, B r s = 0 ∨ B r s = 1) ∧ B.det = k := by
  let D := M.updateCol i (Pi.single j 1)
  have hd : D.det = M.det * k := by
    unfold D
    rw [← cramer_apply, ← det_smul_inv_mulVec_eq_cramer M _ hu, mulVec_single_one,
      Pi.smul_apply, smul_eq_mul, col_apply, hk]
  have hb (r s : I) : D r s = 0 ∨ D r s = 1 := by
    unfold D
    rw [updateCol_apply]
    split
    · exact unit_vec_binary j r
    · exact hM r s
  rcases Int.isUnit_iff.mp hu with h|h
  · exact ⟨D, hb, by rw [hd, h, one_mul]⟩
  · refine ⟨D.submatrix (Equiv.swap i j) id, fun r s => hb _ _, ?_⟩
    rw [det_permute, Equiv.Perm.sign_swap hne, hd, h]
    simp

private lemma place_inverse (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hu : IsUnit M.det) {i j : I} (hk : M⁻¹ i j = k)
    (e : Fin n ≃ I) (r s : Fin n) :
    ∃ U : Mat n, Binary U ∧ (U.det = 1 ∨ U.det = -1) ∧ U⁻¹ r s = k := by
  let p := e.trans (Equiv.swap (e r) i)
  let q := e.trans (Equiv.swap (e s) j)
  refine ⟨M.submatrix q p, fun _ _ => hM _ _, ?_, ?_⟩
  · rw [← Int.isUnit_iff, Int.isUnit_iff_abs_eq, abs_det_submatrix_equiv_equiv]
    exact Int.isUnit_iff_abs_eq.mp hu
  · rw [inv_submatrix_equiv, submatrix_apply]
    simpa only [p, q, Equiv.trans_apply, Equiv.swap_apply_left] using hk

/-- The two witnesses have exactly the requested order and the inverse
coordinate may be specified independently in both directions. -/
theorem endpoints (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hu : IsUnit M.det)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hz : M *ᵥ z = a) (i : I) (hi : z i = k)
    (hn : Fintype.card I + 2 ≤ n) :
    (∃ B : Mat n, Binary B ∧ B.det = k) ∧
    (∀ r s : Fin n, ∃ U : Mat n, Binary U ∧ (U.det = 1 ∨ U.det = -1) ∧ U⁻¹ r s = k) := by
  let d := n - (Fintype.card I + 2)
  obtain ⟨P, v, b, hP, hPu, hb, hv, hvi⟩ := pad_system d hM hu ha hz
  obtain ⟨Q, w, hQ, hQu, hw, hwi⟩ := border_system hP hPu hb hv
  obtain ⟨T, u, hT, hTu, htu, hui⟩ := border_system hQ hQu (unit_vec_binary _) hw
  let J := ((I ⊕ Fin d) ⊕ Unit) ⊕ Unit
  let f : J := .inl (.inl (.inl i))
  let g : J := .inr ()
  have hcol : T⁻¹.col g = u := by
    rw [← mulVec_single_one, ← htu, mulVec_mulVec, nonsing_inv_mul _ hTu, one_mulVec]
  have hk : T⁻¹ f g = k := by
    change (T⁻¹).col g f = k
    rw [hcol]
    unfold f
    rw [hui, hwi, hvi, neg_neg, hi]
  have hc : Fintype.card J = n := by
    simp only [J, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, d]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨?_, place_inverse hT hTu hk e⟩
  obtain ⟨D, hd, hdk⟩ := det_of_inverse hT hTu (by simp [f, g]) hk
  exact ⟨D.submatrix e e, fun _ _ => hd _ _, (det_submatrix_equiv_self e D).trans hdk⟩

end
end BinaryRange

namespace BinaryRange

open Matrix Filter

/-- Finite construction. The same choice of dimensions and radix works
for every signed integer of magnitude strictly below the next power. -/
theorem finite_range {q b R d n : ℕ} {k : ℤ} (hq : ∃ r : ℕ, q = 2^(r+1)) (hb : Had b)
    (hr : 1 ≤ R) (hrm : R ≤ q*b) (he : 2*R + b = q*b + 2)
    (hd : 4*(q*b)+4 < 2^d) (hn : 2*(q*b) + (4*d+1)*(2*q) + 4*d + 4 ≤ n)
    (hk : |k| < (R:ℤ)^(q*b)) :
    (∃ B : Mat n, Binary B ∧ B.det = k) ∧
    (∀ i j : Fin n, ∃ U : Mat n, Binary U ∧
      (U.det = 1 ∨ U.det = -1) ∧ U⁻¹ i j = k) := by
  obtain ⟨H, hs, _, hh⟩ := hb
  obtain ⟨G, hg, hsq⟩ := tensor_holes hq hs hh
  obtain ⟨D, hdet, hbd, hdi, ha⟩ := shifted_system (q*b) R hr
  obtain ⟨p, B, T, hB, hB', hT, hT', hc, hp⟩ :=
    binary_blocks he hd G D hg hsq hbd hdi
  obtain ⟨I, _, _, M, z, a, e, hI, hM, hu, hav, hz, hz'⟩ :=
    eliminate_blocks p B T (G+1) D _ hB hB' hT hT' hdet ha hc hp
  have hdR : (R:ℤ) < 2^d := by exact_mod_cast (show R < 2^d by omega)
  obtain ⟨K, _, _, N, w, c, i, hK, hN, hNu, hcv, hw, hi⟩ :=
    output_powers hM hu hav hz e hz' hr hdR hk
  apply endpoints hN hNu hcv hw i hi
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hI
  omega

/-- The interval theorem. The exponent A is real, and the two existential
matrix witnesses are independent. -/
theorem theorem1_3 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      |(k : ℝ)| ≤ Real.exp (((n : ℝ) / 2) * Real.log ((n : ℝ) / 4)
        - C * (n : ℝ) / (Real.log n) ^ A) →
      (∃ B : Mat n, Binary B ∧ B.det = k) ∧
      (∀ i j : Fin n, ∃ U : Mat n, Binary U ∧
        (U.det = 1 ∨ U.det = -1) ∧ U⁻¹ i j = k) := by
  intro A hA
  obtain ⟨C, hC, he⟩ := eventual_bounds A hA
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨C, hC, N, ?_⟩
  intro n hn k hk
  obtain ⟨q, b, R, d, hq, hb, hr, hrm, hrad, hd, hcost, hlt⟩ := hN n hn
  exact finite_range hq hb hr hrm hrad hd hcost (by exact_mod_cast hk.trans_lt hlt)

end BinaryRange
