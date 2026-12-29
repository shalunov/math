import RR.Brackets
import Mathlib.Analysis.Real.OfDigits
open RR.Transport RR.Enum RR.Cube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Binary
noncomputable section

def bit (v : Bool) : Fin 2 := ⟨v.toNat,by cases v <;> decide⟩
def digits (r : Tape) := fun j => bit (r j)
def number (r : Tape) : Set.Icc (0:ℝ) 1 := ⟨Real.ofDigits (digits r),Real.ofDigits_nonneg _,
  Real.ofDigits_le_one _⟩
def strip (r : Tape) (i : ℕ) : Tape := fun j => r (Nat.pair i j)
def decode (r : Tape) : Point := fun i => number (strip r i)

theorem continuous : Continuous decode := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact Real.continuous_ofDigits.comp (continuous_pi fun j =>
    (continuous_of_discreteTopology (f:=bit)).comp (continuous_apply (Nat.pair i j)))

theorem surjective : Function.Surjective decode := by
  intro z
  have a (i : ℕ) : ∃ x : ℕ → Fin 2, Real.ofDigits x = (z i).val := by
    obtain ⟨x,_,e⟩ := Real.ofDigits_SurjOn (b:=2) (by decide) (z i).property
    exact ⟨_,e⟩
  choose x h using a
  let r := fun k : ℕ => decide ((x k.unpair.1 k.unpair.2).val = 1)
  refine ⟨r,funext fun i => Subtype.ext ?_⟩
  have e : digits (strip r i) = x i := by
    funext j
    simp only [digits,strip,r,Nat.unpair_pair]
    generalize x i j = k
    fin_cases k <;> simp [bit]
  exact (congrArg Real.ofDigits e).trans (h i)

def num (r : Tape) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*num r n + tapeNat r n

theorem num_num {m j : ℕ → ℕ} (a : Num m) (b : Num j) :
    Num (fun n => num (m n).testBit (j n)) := by
  intro O
  exact loop (fun i n => num i.testBit n)
    (fun i n v => 2*v + tapeNat i.testBit n) .zero
    (.sum (product (.const 2) (projR .right)) (digit_r .left (projL .right)))
    (fun _ _ => rfl) (a O) (b O)

theorem num_eq {r s : Tape} {j : ℕ} (h : ∀ i < j, r i = s i) : num r j = num s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [num,num,ih (fun i hi => h i (by omega)),tapeNat,tapeNat,h j (by omega)]

theorem sum_digits (r : Tape) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.ofDigitsTerm (digits r) j) = (num r n:ℝ)/2^n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Real.ofDigitsTerm,num]
    push_cast
    change _ + (tapeNat r n:ℝ) * _ = _
    rw [pow_succ]
    field_simp

theorem bounds (r : Tape) (n : ℕ) :
    (num r n:ℝ) ≤ (number r).val * 2^n ∧ (number r).val * 2^n ≤ (num r n:ℝ)+1 := by
  change _ ≤ Real.ofDigits (digits r) * 2^n ∧ Real.ofDigits (digits r) * 2^n ≤ _
  let z := fun i => digits r (i+n)
  have e : Real.ofDigits (digits r) * 2^n = (num r n:ℝ) + Real.ofDigits z := by
    rw [Real.ofDigits_eq_sum_add_ofDigits _ n,sum_digits,Nat.cast_ofNat,add_mul,
      div_mul_cancel₀ _ (by positivity),mul_right_comm ((2:ℝ)^n)⁻¹,inv_mul_cancel₀ (by positivity),one_mul]
  rw [e]
  exact ⟨le_add_of_nonneg_right (Real.ofDigits_nonneg z),
    add_le_add_right (Real.ofDigits_le_one z) _⟩

theorem lower (r : Tape) (d u v : ℕ) :
    (u:ℝ) < d*(number r).val + v ↔ ∃ n : ℕ, u*2^n < d*num r n + v*2^n := by
  constructor
  · intro p
    obtain ⟨n,t⟩ := Separation.Mesh.fine d p
    refine ⟨n,?_⟩
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith [mul_le_mul_of_nonneg_left (bounds r n).2 (Nat.cast_nonneg (α:=ℝ) d),
      Nat.cast_nonneg (α:=ℝ) d]
  rintro ⟨n,h⟩
  have a := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast at a
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
  linarith [mul_le_mul_of_nonneg_left (bounds r n).1 (Nat.cast_nonneg (α:=ℝ) d)]

theorem upper (r : Tape) (d u v : ℕ) :
    d*(number r).val + v < (u:ℝ) ↔ ∃ n : ℕ, d*(num r n+1) + v*2^n < u*2^n := by
  constructor
  · intro p
    obtain ⟨n,t⟩ := Separation.Mesh.fine d p
    refine ⟨n,?_⟩
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith [mul_le_mul_of_nonneg_left (bounds r n).1 (Nat.cast_nonneg (α:=ℝ) d),
      Nat.cast_nonneg (α:=ℝ) d]
  rintro ⟨n,h⟩
  have a := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast at a
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
  linarith [mul_le_mul_of_nonneg_left (bounds r n).2 (Nat.cast_nonneg (α:=ℝ) d)]
end
end RR.Binary
