import Encoding

/-! Executable binary I/O. Real numbers appear only in the proof of agreement
with the common word interface. -/
namespace CubeRoot.Bits

abbrev Tape := List Bool

def unary (m : ℕ) : Tape := List.replicate m true ++ [false]
def natCode (m : ℕ) : Tape :=
  let ds := Nat.digits 2 m
  unary ds.length ++ ds.map (fun x => decide (x = 1))
def ratCode (q : ℚ) : Tape :=
  decide (q.num < 0) :: (natCode q.num.natAbs ++ natCode q.den)
def mask {n : ℕ} (A : X n) : Tape := List.ofFn fun i : Fin n => decide (i ∈ A)
def write {n : ℕ} (s : Rows ℚ n) : Tape :=
  s.flatMap fun r => mask r.1 ++ ratCode r.2
def input {n : ℕ} (s : Rows ℚ n) : Tape := unary n ++ write s

def readUnary : Tape → ℕ × Tape
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let p := readUnary xs; (p.1+1, p.2)
def readNat (xs : Tape) : ℕ × Tape :=
  let p := readUnary xs
  (Nat.ofDigits 2 ((p.2.take p.1).map Bool.toNat), p.2.drop p.1)
def readRat : Tape → ℚ × Tape
  | [] => (0, [])
  | sign :: xs =>
    let u := readNat xs
    let v := readNat u.2
    let num : ℤ := if sign then -(u.1 : ℤ) else u.1
    (Rat.divInt num v.1, v.2)
def readMask (n : ℕ) (xs : Tape) : X n × Tape :=
  (Finset.univ.filter (fun i : Fin n => xs[i.val]? = some true), xs.drop n)

def readRows (n : ℕ) : ℕ → Tape → Rows ℚ n
  | 0, _ => []
  | fuel+1, xs =>
    if xs = [] then []
    else
      let s := readMask n xs
      let y := readRat s.2
      (s.1, y.1) :: readRows n fuel y.2

def read (xs : Tape) : Σ n, Rows ℚ n :=
  let p := readUnary xs
  ⟨p.1, readRows p.1 p.2.length p.2⟩

theorem readUnary_append (n : ℕ) (t : Tape) : readUnary (unary n ++ t) = (n,t) := by
  induction n with
  | zero => simp [unary, readUnary]
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ],
      List.cons_append, readUnary]
    simp only [ih]

theorem digit (m d : ℕ) (hd : d ∈ Nat.digits 2 m) : (decide (d = 1)).toNat = d := by
  have := Nat.digits_lt_base (by decide : 1 < 2) hd
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> rfl

theorem readNat_append (m : ℕ) (t : Tape) : readNat (natCode m ++ t) = (m,t) := by
  let bs := (Nat.digits 2 m).map fun d => decide (d = 1)
  have eq : bs.map Bool.toNat = Nat.digits 2 m := by
    unfold bs
    rw [List.map_map]
    exact (List.map_congr_left (digit m) : _ = (Nat.digits 2 m).map id).trans (List.map_id _)
  rw [show natCode m = unary bs.length ++ bs by simp [natCode, bs],
    List.append_assoc, readNat, readUnary_append]
  simp only [List.take_left, List.drop_left, eq, Nat.ofDigits_digits]

theorem readRat_append (q : ℚ) (t : Tape) : readRat (ratCode q ++ t) = (q,t) := by
  simp only [ratCode, List.cons_append, List.append_assoc, readRat, readNat_append, decide_eq_true_eq]
  by_cases h : q.num < 0
  · have hneg := Int.natAbs_of_nonneg (show 0 ≤ -q.num by omega)
    rw [Int.natAbs_neg] at hneg
    simp [h,hneg]
  · simp [h, Int.natAbs_of_nonneg (le_of_not_gt h)]

theorem readMask_append {n : ℕ} (A : X n) (tail : Tape) :
    readMask n (mask A ++ tail) = (A, tail) := by
  have hl : (mask A).length = n := by simp [mask]
  refine Prod.ext ?_ ?_
  · ext i
    have hi : i.val < (mask A).length := hl.symm ▸ i.isLt
    change i ∈ Finset.univ.filter (fun j : Fin n => (mask A ++ tail)[j.val]? = some true) ↔ _
    rw [Finset.mem_filter, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    simp [mask]
  · change (mask A ++ tail).drop n = tail
    simpa only [hl] using (List.drop_left (l₁ := mask A) (l₂ := tail))

theorem read_write {n : ℕ} (s : Rows ℚ n) (r : ℕ) (hr : (write s).length ≤ r) :
    readRows n r (write s) = s := by
  induction s generalizing r with
  | nil => cases r <;> simp [write, readRows]
  | cons e l ih =>
    have h : write (e :: l) = mask e.1 ++ (ratCode e.2 ++ write l) := by simp [write]
    have pos : write (e :: l) ≠ [] := by simp [h,ratCode]
    have hlen : (write l).length < (write (e :: l)).length := by
      simp only [h,List.length_append,ratCode,List.length_cons]; omega
    cases r with
    | zero => omega
    | succ r =>
      rw [readRows, ite_eq_right pos, h]
      simp only [readMask_append, readRat_append, ih r (by omega)]

theorem read_input {n : ℕ} (s : Rows ℚ n) : read (input s) = ⟨n,s⟩ := by
  rw [read, input, readUnary_append]
  simp only [read_write _ _ le_rfl]

noncomputable section
def realize (xs : Tape) : Machine.Word := xs.map fun b => (b.toNat : ℝ)

theorem unary_eq (n : ℕ) : realize (unary n) = Machine.unary n := by
  simp [realize, unary, Machine.unary]

theorem natCode_eq (n : ℕ) : realize (natCode n) = Machine.natCode n := by
  have he : ((Nat.digits 2 n).map fun x => decide (x = 1)).map
      (fun b => (b.toNat : ℝ)) = (Nat.digits 2 n).map (fun d : ℕ => (d : ℝ)) := by
    rw [List.map_map]
    exact List.map_congr_left fun d hd => congrArg Nat.cast (digit n d hd)
  unfold natCode Machine.natCode
  dsimp only
  rw [realize, List.map_append, he]
  rw [show ((unary (Nat.digits 2 n).length).map fun b => (b.toNat : ℝ)) =
      Machine.unary _ from unary_eq _]
  simp
  induction Nat.digits 2 n with
  | nil => rfl
  | cons d ds ih => simp [ih]

theorem write_eq {n : ℕ} (s : Rows ℚ n) : realize (write s) = encode rationalBits s := by
  have row (q : ℚ) : realize (ratCode q) = Machine.ratCode q := by
    have h₁ := natCode_eq q.num.natAbs
    have h₂ := natCode_eq q.den
    unfold realize at *
    by_cases h : q.num < 0 <;> simp [ratCode, Machine.ratCode, h, h₁, h₂]
  have key (A : X n) : realize (mask A) = Machine.mask A := by
    simp only [realize,mask, List.map_ofFn, Machine.mask]
    apply congrArg List.ofFn
    funext i
    by_cases h : i ∈ A <;> simp [h]
  unfold realize at *
  induction s with
  | nil => rfl
  | cons e l ih =>
    simp only [write, encode, List.flatMap_cons, List.map_append, key, row, rationalBits] at *
    rw [ih]

theorem write_length {n : ℕ} (s : Rows ℚ n) :
    (write s).length = (encode rationalBits s).length := by
  rw [← write_eq, realize, List.length_map]

theorem input_length {n : ℕ} (s : Rows ℚ n) :
    (input s).length = (Machine.unary n ++ encode rationalBits s).length := by
  simp [input, write_length, unary, Machine.unary]

end
end CubeRoot.Bits
