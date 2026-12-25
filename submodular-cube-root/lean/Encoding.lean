import CubeRootTargets
import Solution.Machine
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Size and interpretation of the sample and atom encodings

The bit model uses a sign bit and two self-delimiting binary naturals.
Each atom or input row begins with its full ground-set mask.
-/

noncomputable section
namespace CubeRoot
open Cube.Fit Cube.Fit.Bounded Machine

private lemma code_length {K : Type} {n : ℕ} (M : Model K) (S : Rows K n) :
    (encode M S).length = ∑ i : Fin S.length, ((M.code (S.get i).2).length + n) := by
  conv_lhs => rw [← List.ofFn_get S, encode, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  simp [mask, Nat.add_comm]

theorem real_encoding_length {n : ℕ} (S : Rows ℝ n) :
    (encode exactReal S).length = S.length * (n+1) := by
  rw [code_length]
  simp [exactReal, Nat.add_comm]

private lemma digits_log (m : ℕ) :
    m.log2 ≤ (Nat.digits 2 m).length ∧ (Nat.digits 2 m).length ≤ m.log2 + 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [Nat.length_digits 2 m (by decide) hm, Nat.log2_eq_log_two]

private lemma rat_length (q : ℚ) :
    (ratCode q).length =
      2 * (Nat.digits 2 q.num.natAbs).length + 2 * (Nat.digits 2 q.den).length + 3 := by
  simp [ratCode, natCode, unary]
  omega

private lemma bits_sum {n : ℕ} (S : Rows ℚ n) :
    Rational.sampleBits S.get = ∑ i : Fin S.length,
      ((S.get i).2.num.natAbs.log2 + (S.get i).2.den.log2 + 3 + n) := by
  simp [Rational.sampleBits, Rational.labelBits, Finset.sum_add_distrib]

theorem samples_bits_le {n : ℕ} (S : Rows ℚ n) :
    Rational.sampleBits S.get ≤ (unary n ++ encode rationalBits S).length := by
  rw [bits_sum, List.length_append, code_length]
  refine (Finset.sum_le_sum ?_).trans (Nat.le_add_left _ _)
  intro i _
  change _ ≤ (ratCode (S.get i).2).length + n
  rw [rat_length]
  have := digits_log (S.get i).2.num.natAbs
  have := digits_log (S.get i).2.den
  omega

theorem input_bits_le {n : ℕ} (S : Rows ℚ n) :
    (unary n ++ encode rationalBits S).length ≤ n + 1 + 3 * Rational.sampleBits S.get := by
  rw [bits_sum, List.length_append, code_length, Finset.mul_sum]
  refine Nat.add_le_add (by simp [unary]) (Finset.sum_le_sum ?_)
  intro i _
  change (ratCode (S.get i).2).length + n ≤ _
  rw [rat_length]
  have := digits_log (S.get i).2.num.natAbs
  have := digits_log (S.get i).2.den
  omega

theorem output_bits_le {n w : ℕ} (S : Rows ℚ n) (h : ∀ r ∈ S, Coin.Small w r.2) :
    (encode rationalBits S).length ≤ S.length * (n + 4*w + 7) := by
  have bound (m : ℕ) (hm : m ≤ 2^w) : (Nat.digits 2 m).length ≤ w+1 :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr
      (hm.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)))
  rw [code_length]
  refine le_trans (b := ∑ _i : Fin S.length, (n + 4*w + 7)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  change (ratCode (S.get i).2).length + n ≤ _
  rw [rat_length]
  obtain ⟨hn, hd⟩ := h _ (S.get_mem i)
  have := bound _ hn
  have := bound _ hd
  omega

namespace Machine

/-- A word whose every cell is a bit. -/
def Binary (xs : Word) := ∀ x ∈ xs, x = 0 ∨ x = 1

lemma Binary.append {xs ys : Word} (hx : Binary xs) (hy : Binary ys) : Binary (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (hx x) (hy x)

lemma unary_binary (n : ℕ) : Binary (unary n) := by
  intro x hx
  simp [unary, List.mem_replicate] at hx
  tauto

private lemma natCode_eq (n : ℕ) :
    natCode n = unary (Nat.digits 2 n).length ++
      (Nat.digits 2 n).map (fun d : ℕ => (d : ℝ)) := by
  simp [natCode]
  induction Nat.digits 2 n with
  | nil => rfl
  | cons d ds ih => simp [ih]

lemma natCode_binary (n : ℕ) : Binary (natCode n) := by
  rw [natCode_eq]
  refine (unary_binary _).append ?_
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  have h := Nat.digits_lt_base (by decide : 1 < 2) hm
  rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> simp [h]

lemma ratCode_binary (q : ℚ) : Binary (ratCode q) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · split <;> simp
  · exact ((natCode_binary _).append (natCode_binary _)) _ h

lemma mask_binary {n : ℕ} (A : X n) : Binary (mask A) := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  split <;> simp

theorem rows_binary {n : ℕ} (S : Rows ℚ n) : Binary (encode rationalBits S) := by
  intro x hx
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hx
  exact ((mask_binary r.1).append (ratCode_binary r.2)) _ hr

theorem input_binary {n : ℕ} (S : Rows ℚ n) : Binary (unary n ++ encode rationalBits S) :=
  (unary_binary n).append (rows_binary S)

/-- The decoders specify behavior on valid encodings, leaving any suffix intact. -/
def readUnary : Word → ℕ × Word
  | [] => (0, [])
  | x :: xs =>
    if x = 0 then (0, xs)
    else let p := readUnary xs; (p.1 + 1, p.2)

theorem readUnary_append (m : ℕ) (tail : Word) : readUnary (unary m ++ tail) = (m, tail) := by
  induction m with
  | zero => simp [unary, readUnary]
  | succ m ih =>
    rw [show unary (m+1) = 1 :: unary m by simp [unary, List.replicate_succ],
      List.cons_append, readUnary]
    simp [ih]

def readBit (x : ℝ) : ℕ := if x = 0 then 0 else 1

private lemma read_digits (m : ℕ) :
    ((Nat.digits 2 m).map (fun d : ℕ => (d : ℝ))).map readBit = Nat.digits 2 m := by
  rw [List.map_map]
  refine (List.map_congr_left ?_ : _ = (Nat.digits 2 m).map id).trans (List.map_id _)
  intro d hd
  have h := Nat.digits_lt_base (by decide : 1 < 2) hd
  rcases (show d = 0 ∨ d = 1 by omega) with hd | hd <;> simp [readBit, hd]

def readNat (xs : Word) : ℕ × Word :=
  let p := readUnary xs
  (Nat.ofDigits 2 ((p.2.take p.1).map readBit), p.2.drop p.1)

theorem readNat_append (m : ℕ) (tail : Word) : readNat (natCode m ++ tail) = (m, tail) := by
  let ds := (Nat.digits 2 m).map (fun d : ℕ => (d : ℝ))
  have h : natCode m = unary ds.length ++ ds := by rw [natCode_eq]; simp [ds]
  rw [h, List.append_assoc, readNat, readUnary_append]
  simp only [List.take_left, List.drop_left]
  rw [show ds.map readBit = Nat.digits 2 m from read_digits m, Nat.ofDigits_digits]

def readRat : Word → ℚ × Word
  | [] => (0, [])
  | x :: xs =>
    let u := readNat xs
    let v := readNat u.2
    let num : ℤ := if x = 0 then u.1 else -(u.1 : ℤ)
    (Rat.divInt num v.1, v.2)

theorem readRat_append (q : ℚ) (tail : Word) : readRat (ratCode q ++ tail) = (q, tail) := by
  simp only [ratCode, List.cons_append, List.append_assoc, readRat, readNat_append]
  by_cases h : q.num < 0
  · have hneg := Int.natAbs_of_nonneg (show 0 ≤ -q.num by omega)
    rw [Int.natAbs_neg] at hneg
    simp [h, hneg]
  · simp [h, Int.natAbs_of_nonneg (le_of_not_gt h)]

def readMask (n : ℕ) (xs : Word) : X n × Word :=
  (Finset.univ.filter (fun i : Fin n => xs[i.val]? = some 1), xs.drop n)

theorem readMask_append {n : ℕ} (A : X n) (tail : Word) :
    readMask n (mask A ++ tail) = (A, tail) := by
  have hl : (mask A).length = n := by simp [mask]
  refine Prod.ext ?_ ?_
  · ext i
    have hi : i.val < (mask A).length := hl.symm ▸ i.isLt
    change i ∈ Finset.univ.filter (fun j : Fin n => (mask A ++ tail)[j.val]? = some 1) ↔ _
    rw [Finset.mem_filter, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    simp [mask]
  · change (mask A ++ tail).drop n = tail
    simpa only [hl] using (List.drop_left (l₁ := mask A) (l₂ := tail))

def readReal (xs : Word) : ℝ × Word := (xs.headD 0, xs.tail)

/-- The fuel bounds the number of rows, including when n = 0. -/
def readRowsAux {K : Type} (n : ℕ) (read : Word → K × Word) : ℕ → Word → Rows K n
  | 0, _ => []
  | fuel + 1, xs =>
    if xs = [] then []
    else
      let s := readMask n xs
      let y := read s.2
      (s.1, y.1) :: readRowsAux n read fuel y.2

def readRows {K : Type} (n : ℕ) (read : Word → K × Word) (xs : Word) : Rows K n :=
  readRowsAux n read xs.length xs

theorem readRows_encode {K : Type} {n : ℕ} (M : Model K) (read : Word → K × Word)
    (hr : ∀ k tail, read (M.code k ++ tail) = (k, tail)) (hp : ∀ k, M.code k ≠ [])
    (S : Rows K n) : readRows n read (encode M S) = S := by
  suffices h : ∀ fuel, (encode M S).length ≤ fuel →
      readRowsAux n read fuel (encode M S) = S from h _ le_rfl
  induction S with
  | nil =>
    rintro (_ | _) _ <;> simp [encode, readRowsAux]
  | cons r S ih =>
    have he : encode M (r :: S) = mask r.1 ++ (M.code r.2 ++ encode M S) := by
      simp [encode]
    have hw : encode M (r :: S) ≠ [] := by simp [he, hp r.2]
    have hg : (encode M S).length < (encode M (r :: S)).length := by
      have := List.length_pos_iff.mpr (hp r.2)
      rw [he, List.length_append, List.length_append]
      omega
    rintro (_ | fuel) h
    · omega
    · rw [readRowsAux, ite_eq_right hw, he]
      simp only [readMask_append, hr, ih fuel (by omega)]

def readInput {K : Type} (read : Word → K × Word) (xs : Word) : Σ n, Rows K n :=
  let p := readUnary xs
  ⟨p.1, readRows p.1 read p.2⟩

theorem readRatInput {n : ℕ} (S : Rows ℚ n) :
    readInput readRat (unary n ++ encode rationalBits S) = ⟨n, S⟩ := by
  rw [readInput, readUnary_append]
  simp only [readRows_encode rationalBits readRat readRat_append (fun q => by simp [rationalBits, ratCode])]

theorem readRealInput {n : ℕ} (S : Rows ℝ n) :
    readInput readReal (unary n ++ encode exactReal S) = ⟨n, S⟩ := by
  rw [readInput, readUnary_append]
  simp only [readRows_encode exactReal readReal (fun _ _ => rfl) (fun _ => by simp [exactReal])]

end Machine
end CubeRoot
