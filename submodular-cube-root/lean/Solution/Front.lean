import Solution.Output

/-! ## Front end of the learner

Exact-real arithmetic and comparisons have unit charge. Natural row indices,
loop counters, individual bits and address selection are control data.
Mask processing is charged separately for each bit. A rounded integer is
converted to a field register a bit at a time. There is no arbitrary
integer-to-field instruction. All counts here precede the individual solves.
-/
noncomputable section
open Finset
namespace Cube.Fit.Bounded

variable {V : Type} [Fintype V] {m : ℕ}

/-- In parallel with the counter, form the next input size, keep the current
root, compute its cube by two multiplications and compare. The larger charge
includes incrementing the root. -/
def rootScan : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let t := rootScan n
    if n+1 ≤ t.1^3 then (t.1,t.2+4) else (t.1+1,t.2+5)

theorem rootScan_spec (n : ℕ) :
    (rootScan n).1 = Learner.root n ∧ (rootScan n).2 ≤ 1 + 5*n := by
  induction n with
  | zero => simp [rootScan,Learner.root]
  | succ n ih =>
    simp only [rootScan,Learner.root,ih.1]
    split <;> dsimp only <;> exact ⟨rfl,by omega⟩

/-- Read r bits of a natural in order from the leading bit, keeping
    leading zeroes. Charge a doubling and a bit addition each time. -/
def readBits : ℕ → ℕ → ℝ × ℕ
  | 0,_ => (0,1)
  | r+1,y =>
    let t := readBits r (y/2)
    (t.1+t.1 + if y%2 = 0 then 0 else 1,t.2+2)

lemma readBits_cost (r y : ℕ) : (readBits r y).2 = 1 + 2*r := by
  induction r generalizing y with
  | zero => simp [readBits]
  | succ r ih =>
    simp only [readBits,ih]
    omega

lemma readBits_eq (r y : ℕ) (h : y < 2^r) : (readBits r y).1 = y := by
  induction r generalizing y with
  | zero =>
    have e : y = 0 := by rw [pow_zero] at h;omega
    simp [readBits,e]
  | succ r ih =>
    rw [pow_succ] at h
    have ht : y/2 < 2^r := by omega
    rw [readBits]
    simp only [ih _ ht]
    split
    · exact_mod_cast (show y/2+y/2+0 = y by omega)
    · exact_mod_cast (show y/2+y/2+1 = y by omega)

/-- Reconstruct the integer, divide by 1000 and do the bounded dyadic
    search using exact arithmetic and comparisons. -/
def prepareScale (N y : ℕ) : ℝ × ℕ :=
  let p := readBits (N+1) y
  let t := Binary.FieldSearch.run (N+10) (p.1/1000)
  (t.1,p.2+1+t.2)

lemma prepareScale_spec (N y : ℕ) (hp : 0 < y) (hy : y ≤ 2^N) :
    (prepareScale N y).1 = (roundedScale N y : ℝ) := by
  have h := hy.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self N))
  simp only [prepareScale,readBits_eq _ _ h]
  exact (Binary.FieldSearch.rounded_exact hp hy).1

lemma prepareScale_cost (N y : ℕ) : (prepareScale N y).2 ≤ 9*N+75 := by
  simp only [prepareScale,readBits_cost]
  have b := Binary.FieldSearch.arithmetic_cost (N+10) ((readBits (N+1) y).1/1000)
  omega

def labelWork (v : Fin m → ℝ) : ℕ :=
  let r := List.finRange m
  let p := Round.tally v r
  let a := fun i => Round.process v r p.out i
  p.ops + p.cmp + ∑ i, ((a i).ops + (a i).cmp)

lemma labelWork_le (v : Fin m → ℝ) : labelWork v ≤ m*(7*m^2+44*m+46) :=
  (Round.all_rows v).2

/-- Full pairwise comparisons. Deduplicate by recognizing the first positive
    occurrence of each key, then rank distinct keys by strict comparison.
    The positions are integer counters. -/
def orderWork (v L : Fin m → ℝ) : ℕ :=
  m + (∑ _i ∈ positiveRows v, ∑ _j ∈ positiveRows v, 1) +
      (∑ _z ∈ keys v L, ∑ _u ∈ keys v L, 1)

lemma positive_size (v : Fin m → ℝ) : (positiveRows v).card ≤ m :=
  (card_le_univ _).trans (Fintype.card_fin m).le

lemma keys_size (v L : Fin m → ℝ) : (keys v L).card ≤ m :=
  card_image_le.trans (positive_size _)

lemma orderWork_le (v L : Fin m → ℝ) : orderWork v L ≤ m + m*m + m*m := by
  simp only [orderWork,sum_const,smul_eq_mul,mul_one]
  have p := positive_size v
  have h := keys_size v L
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul p p) _) (Nat.mul_le_mul h h)

/-- A group requires a zero-initialized mask, a scan of all sample indices
    to identify the earlier, zero and current rows, a union of the earlier
    and zero rows, and a crop for each current row. Reading two bits and
    writing the result of their Boolean operation costs four units. The
    ascending scan of row indices already orders the group's rows. -/
def maskWork (n : ℕ) (v L : Fin m → ℝ) (z : ℝ) : ℕ :=
  n + 6*m +
    (∑ _j ∈ univ.filter (fun j => v j = 0 ∨ L j < z), 4*n) +
    (∑ _j ∈ block v L z, 4*n)

lemma maskWork_le (n : ℕ) (v L : Fin m → ℝ) (z : ℝ) :
    maskWork n v L z ≤ n + 6*m + m*(4*n) + m*(4*n) := by
  simp only [maskWork,sum_const,smul_eq_mul]
  have d (J : Finset (Fin m)) : J.card ≤ m := (card_le_univ J).trans (Fintype.card_fin m).le
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (d _)) _)
    (Nat.mul_le_mul_right _ (d _))

def groupWork (n : ℕ) (v L : Fin m → ℝ) (y : Fin m → ℕ) (N : ℕ) (z : ℝ) : ℕ :=
  maskWork n v L z + ∑ i ∈ block v L z, (prepareScale N (y i)).2

def groupMax (n m : ℕ) :=
  n + 6*m + m*(4*n) + m*(4*n) + m*(9*(10 + m*(11+m))+75)

lemma groupWork_le (n : ℕ) (v L : Fin m → ℝ) (y : Fin m → ℕ) (z : ℝ) :
    groupWork n v L y (Round.bits (Round.count v)) z ≤ groupMax n m := by
  have h : Round.count v ≤ m := positive_size v
  have bn : Round.bits (Round.count v) ≤ 10 + m*(11+m) :=
    (Round.bits_polynomial _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left h _)) _)
  apply Nat.add_le_add (maskWork_le _ _ _ _)
  apply le_trans (b := ∑ _i ∈ block v L z, (9*(10+m*(11+m))+75))
  · apply sum_le_sum
    intro i _
    exact (prepareScale_cost _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bn) _)
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin m).le)

/-- The scale charge uses the very same integer bound and rounded numerator
    as solveBlock. Its equality holds for every row actually processed. -/
lemma prepared_row (v : Fin m → ℝ) (z : ℝ) (i : Fin m)
    (hi : i ∈ block v (Round.key v (List.finRange m) (Round.count v)) z) :
    let N := Round.count v
    let y := Round.code v (List.finRange m) N i
    (prepareScale (Round.bits N) y).1 = (roundedScale (Round.bits N) y : ℝ) := by
  have hp := (mem_block.mp hi).1
  have h := Round.ceiling_spec v (List.finRange m) (m := Round.count v) le_rfl i hp
  have keypos := (Round.group_bounds v (List.finRange m) (m := Round.count v) le_rfl i hp).1
  have pos : 0 < (Round.code v (List.finRange m) (Round.count v) i : ℝ) :=
    lt_of_lt_of_le (by positivity) h.1
  exact prepareScale_spec _ _ (by exact_mod_cast pos) h.2.2

/-- Tally, grouping, rounded-label construction, bounded root computation,
    pairwise key order, and one mask and scale pass per observed group. -/
def prep (s : Sample V m) : ℕ :=
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  (rootScan (Fintype.card V)).2 + labelWork v + orderWork v L +
    ∑ z ∈ keys v L, groupWork (Fintype.card V) v L y (Round.bits N) z

def prepMax (n m : ℕ) :=
  (1 + 5*n) + m*(7*m^2 + 44*m + 46) + (m + m*m + m*m) + m*groupMax n m

theorem prep_le (s : Sample V m) : prep s ≤ prepMax (Fintype.card V) m := by
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  let n := Fintype.card V
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (rootScan_spec n).2 (labelWork_le v)) (orderWork_le v L)) ?_
  apply le_trans (b := ∑ _z ∈ keys v L, groupMax n m)
  · exact sum_le_sum fun z _ => groupWork_le n v L y z
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (keys_size v L)

end Cube.Fit.Bounded

